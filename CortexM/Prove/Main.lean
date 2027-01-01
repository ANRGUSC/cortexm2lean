import CortexM.Prove.LoopCell
import CortexM.Prove.Rounds
import CortexM.Prove.Lists
import CortexM.Prove.TruthTac
/-! The tactic `prove_contract` for goals `MeetsContract image signature contract`. -/
namespace CortexM.Prove
open CortexM.Machine CC2Lean

section
variable {ps : List Param} {vs : List (BitVec 64)} {bss : List (List Byte)} {sg w : Bool}
theorem typed_nil (h : typed [] vs bss = true) : vs = [] ∧ bss = [] := by
  cases vs <;> cases bss <;> simp_all [typed]
theorem typed_int {n : Nat} (m : Nat) (hm : m = 8 * n) (h8 : m ≤ 64) (h : typed (.int n sg :: ps) vs bss = true) :
    ∃ (x : BitVec m) (vs' : List (BitVec 64)), vs = x.setWidth 64 :: vs' ∧ typed ps vs' bss = true := by
  subst hm
  cases vs with
  | nil => cases bss <;> simp [typed] at h
  | cons v vs =>
    have h : v.toNat < 2 ^ (8 * n) ∧ typed ps vs bss = true := by simpa [typed] using h
    refine ⟨v.setWidth (8 * n), vs, ?_, h.2⟩
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt v.isLt]
theorem typed_int8 (h : typed (.int 8 sg :: ps) vs bss = true) :
    ∃ (hi lo : Word) (vs' : List (BitVec 64)), vs = (hi ++ lo) :: vs' ∧ typed ps vs' bss = true := by
  cases vs with
  | nil => cases bss <;> simp [typed] at h
  | cons v vs =>
    refine ⟨v.extractLsb' 32 32, v.extractLsb' 0 32, vs, ?_, by cases bss <;> simp_all [typed]⟩
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h : i < 32
    · simp [h]
    · simp [h, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]
theorem typed_region (h : typed (.region w :: ps) vs bss = true) :
    ∃ (B : List Byte) (bss' : List (List Byte)), bss = B :: bss' ∧ typed ps vs bss' = true := by
  cases bss with
  | nil => cases vs <;> simp [typed] at h
  | cons B bss => exact ⟨B, bss, rfl, by cases vs <;> simpa [typed] using h⟩
theorem len_nil {α} {l : List α} (h : l.length = ([] : List (List Byte)).length) : l = [] := List.length_eq_zero_iff.1 h
theorem len_cons {α} {l : List α} {B : List Byte} (h : l.length = (B :: bss).length) :
    ∃ a l', l = a :: l' ∧ l'.length = bss.length := by
  cases l with
  | nil => simp at h
  | cons a l => exact ⟨a, l, rfl, by simpa using h⟩
theorem not_not_mp {p : Prop} (h : ¬ ¬ p) : p := Classical.not_not.1 h
theorem list_nil {l : List Byte} (h : l.length = 0) : l = [] := List.length_eq_zero_iff.1 h
theorem list_cons {l : List Byte} {n : Nat} (h : l.length = n + 1) : ∃ a l', l = a :: l' ∧ l'.length = n := by
  cases l with
  | nil => simp at h
  | cons a l => exact ⟨a, l, rfl, by simpa using h⟩
theorem hi_append (hi lo : Word) : ((hi ++ lo : BitVec 64) >>> 32).setWidth 32 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hi']
  simp [show ¬ 32 + i < 32 by omega]
theorem lo_append (hi lo : Word) : (hi ++ lo : BitVec 64).setWidth 32 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi']; simp
end

open Lean Meta Elab Tactic

initialize cmTrace : Unit ← pure ()

unsafe def evalE (α) (ty : Expr) (e : Expr) : MetaM α := evalExpr α ty e

/-- Context of the executor. `late`: see `Cx.late`. -/
unsafe def mkCx (imgE : Expr) (late : Bool := false) : MetaM Cx := do
  let image ← evalE Image (mkConst ``Image) imgE
  let some ext ← getSimpExtension? `cm_val | throwError "cm_val"
  let sctx ← Simp.mkContext (config := { failIfUnchanged := false, ground := false }) (simpTheorems := #[← ext.getTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let procs ← Simp.getSimprocs
  let mut sctx := sctx
  for d in ← getLCtx do
    if d.userName == `halign then
      sctx := sctx.setSimpTheorems (sctx.simpTheorems.push (← ({} : SimpTheorems).add (.fvar d.fvarId) #[] d.toExpr))
  let mut own : Simp.Simprocs := {}
  for n in #[``divLt, ``divLe, ``linAdd, ``linSub, ``linNeg, ``litFirst, ``msbLit, ``extApp, ``setApp, ``shrApp, ``maskLit, ``andMasks, ``orMask] do own ← own.add n true
  if late then for n in #[``maskFlip, ``wireOr, ``wireAnd, ``wireApp, ``wireShl, ``wireShr, ``wireRor, ``wireExt, ``wireSet] do own ← own.add n true
  return { image, imgE, sctx, late, procs := #[procs, own], failed := ← IO.mkRef none, running := ← IO.mkRef none, asked := ← IO.mkRef {}, askedCell := ← IO.mkRef {}, cellRun := ← IO.mkRef false, stat := ← IO.mkRef {}, ends := ← IO.mkRef 0, other := ← IO.mkRef none, lateTry := ← IO.mkRef none, hold := ← IO.mkRef none }

/-- Names of the definitions that a contract is made of. -/
partial def ownDefs (n : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some mod := env.getModuleIdxFor? n | return #[n]
  let rec go (n : Name) (seen : Array Name) : Array Name :=
    if seen.contains n then seen
    else if env.getModuleIdxFor? n != some mod then seen
    else match env.find? n with
      | some (.defnInfo d) =>
        let seen := seen.push n
        d.value.getUsedConstants.foldl (fun s c => go c s) seen
      | _ => seen
  return go n #[]

/-- Take conjunctions and equations with a variable apart, until none is left. -/
partial def splitFacts (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``And 2 then
      let some #[s] ← some <$> g.cases d.fvarId | return g
      return ← splitFacts s.mvarId
    if ty.isConstOf ``True || ty == mkNot (mkConst ``False) then
      if let some g ← observing? (g.clear d.fvarId) then return ← splitFacts g
    if ty.isConstOf ``False then
      g.assign (← mkFalseElim (← g.getType) d.toExpr); return none
    if let some (_, a, b) := ty.eq? then
      if (a.isFVar && !b.containsFVar a.fvarId!) || (b.isFVar && !a.containsFVar b.fvarId!) then
        if let some g ← observing? (subst g d.fvarId) then return ← splitFacts g
  return some g

/-- Name the bytes of the regions of known, small size. -/
partial def listVars : TacticM Unit := do
  let g ← getMainGoal
  let found? ← g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
      let some n := natLit? b | continue
      if a.isAppOfArity ``List.length 2 && a.appArg!.isFVar && n ≤ 40 then
        return some (d.fvarId, a.appArg!.fvarId!, n)
    return none
  let some (h, l, n) := found? | return
  let base ← g.withContext do return (← l.getUserName).eraseMacroScopes
  let rfl' := mkIdent `rfl
  let mut hS ← g.withContext <| Lean.Elab.Term.exprToSyntax (mkFVar h)
  for j in [0:n] do
    let hn := mkIdent (.mkSimple s!"hl{base}{j}")
    evalTactic (← `(tactic| obtain ⟨$(mkIdent (.mkSimple s!"{base}b{j}")), $(mkIdent (.mkSimple s!"{base}t{j}")), $rfl', $hn⟩ := list_cons $hS))
    hS := hn
  evalTactic (← `(tactic| obtain $rfl' := list_nil $hS))
  for j in [0:n] do evalTactic (← `(tactic| try clear $(mkIdent (.mkSimple s!"hl{base}{j}"))))
  listVars

elab "cm_facts" : tactic => do
  match ← splitFacts (← getMainGoal) with
  | some g => replaceMainGoal [g]
  | none => replaceMainGoal []

/-- Unfold the precondition into facts. The definitions in `folded` stay as they are. -/
def preFacts (folded : Array Name := #[]) : TacticM Unit := do
  let g ← getMainGoal
  let hpre := mkIdent `hpre
  let c ← g.withContext do
    let some d := (← getLCtx).findFromUserName? `hpre | throwError "no hpre"
    let some (_, a, _) := (← instantiateMVars d.type).eq? | throwError "hpre"
    return a.getAppFn.constName?.getD .anonymous
  let c ← g.withContext do
    if c != ``Contract.pre then pure c else
      let some d := (← getLCtx).findFromUserName? `hpre | throwError "no hpre"
      let some (_, a, _) := (← instantiateMVars d.type).eq? | throwError "hpre"
      pure (a.getAppArgs[0]!.constName?.getD .anonymous)
  let v ← getConstInfoDefn c
  let some pre := v.value.getAppArgs[0]!.constName? | throwError "contract"
  let defs := (← ownDefs pre).filter (!folded.contains ·)
  let ids := (#[c] ++ defs).map fun n => mkIdent n
  evalTactic (← `(tactic| (try simp [-BitVec.toNat_setWidth, -BitVec.toNat_append, -List.getD_eq_getElem?_getD, -List.headD_eq_head?_getD, List.getD_cons_zero, List.getD_cons_succ, $[$ids:ident],*, cm_val, cm_post, slice, le] at $hpre:ident)))
  -- a pattern on the bytes of a region
  for _ in [0:4] do
    if (← getGoals).isEmpty then break
    let isMatch ← (← getMainGoal).withContext do
      let some d := (← getLCtx).findFromUserName? `hpre | return false
      let ty ← instantiateMVars d.type
      let some (_, a, _) := ty.eq? | return false
      return (← isMatcherApp a)
    unless isMatch do break
    evalTactic (← `(tactic| split at $hpre:ident <;> try contradiction))
    evalTactic (← `(tactic| all_goals (try simp only [List.cons.injEq, and_true, List.getD_cons_zero, List.getD_cons_succ] at *)))
    evalTactic (← `(tactic| all_goals cm_facts))
    evalTactic (← `(tactic| all_goals (try simp [-BitVec.toNat_setWidth, -BitVec.toNat_append, -List.getD_eq_getElem?_getD, -List.headD_eq_head?_getD, List.getD_cons_zero, List.getD_cons_succ, $[$ids:ident],*, cm_val, cm_post, slice, le] at $hpre:ident)))
  if !(← getGoals).isEmpty then
    evalTactic (← `(tactic| cm_facts))
    if !(← getGoals).isEmpty then
      listVars
      evalTactic (← `(tactic| try simp only [List.length_cons, List.length_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add, Nat.reduceAdd] at *))
      evalTactic (← `(tactic| cm_facts))
      -- facts about lists that are explicit now
      let mut names := #[]
      if (← getGoals).isEmpty then return
      for d in ← (← getMainGoal).withContext getLCtx do
        if d.isImplementationDetail then continue
        let ty ← (← getMainGoal).withContext (instantiateMVars d.type)
        if [``Eq, ``LE.le, ``LT.lt, ``Not].any (ty.isAppOf ·) && (ty.find? fun x => (x.isAppOfArity ``List.take 3 || x.isAppOfArity ``List.drop 3 || x.isAppOfArity ``slice 3) && x.appArg!.isAppOf ``List.cons || x.isAppOfArity ``Decidable.decide 2).isSome then
          names := names.push d.fvarId
      for x in names do
        let some g ← (← getGoals).head?.mapM pure | return
        unless (← g.getDecl).lctx.contains x do continue
        let hS ← g.withContext <| Lean.Elab.Term.exprToSyntax (mkFVar x)
        evalTactic (← `(tactic| try simp [-BitVec.toNat_setWidth, -BitVec.toNat_append, -List.getD_eq_getElem?_getD, -List.headD_eq_head?_getD, List.getD_cons_zero, List.getD_cons_succ, $[$ids:ident],*, cm_val, cm_post, slice, le] at $(⟨hS⟩):term))
      if !(← getGoals).isEmpty then evalTactic (← `(tactic| cm_facts))

elab "cm_pre" : tactic => preFacts

theorem ne_of_not_and {α : Sort u} {x v : α} {A : α → Prop} (h : ¬ (A x ∧ x = v)) (hA : A v) : ¬ x = v :=
  fun e => h ⟨e ▸ hA, e⟩

/-- Use a new fact: substitute a variable, or rewrite the state with it. `none` if it settles the goal. -/
partial def absorb (g : MVarId) (h : FVarId) : X (Option MVarId) := g.withContext do
  let P ← instantiateMVars (← h.getType)
  if let some p := (P.not?).bind (·.not?) then
    if let some h' ← observing? (m := MetaM) (mkAppM ``not_not_mp #[mkFVar h]) then
      let (h', g') ← (← g.assert `h p h').intro1P
      let g' ← try g'.clear h catch _ => pure g'
      return ← absorb g' h'
  if P.isAppOfArity ``And 2 then
    let (h1, g1) ← (← g.assert `h P.appFn!.appArg! (mkApp3 (mkConst ``And.left) P.appFn!.appArg! P.appArg! (mkFVar h))).intro1P
    let (h2, g1) ← (← g1.assert `h P.appArg! (← g1.withContext <| mkAppM ``And.right #[mkFVar h])).intro1P
    let g1 ← try g1.clear h catch _ => pure g1
    let some g2 ← absorb g1 h1 | return none
    if (← g2.getDecl).lctx.contains h2 then return ← absorb g2 h2 else return some g2
  if let some q := P.not? then
    -- `¬ (A ∧ x = v)` where `A` holds for `v`
    if q.isAppOfArity ``And 2 then
      let A := q.appFn!.appArg!
      if let some (α, x, v) := q.appArg!.eq? then
        if x.isFVar && !v.hasFVar then
          let f ← mkLambdaFVars #[x] A
          let Av := (mkApp f v).headBeta
          if !Av.hasFVar then
            if let some hA ← observing? (m := MetaM) (decideChecked Av) then
              let hne := mkAppN (mkConst ``ne_of_not_and [← getLevel α]) #[α, x, v, f, mkFVar h, hA]
              let (h', g') ← (← g.assert `h (mkNot q.appArg!) (mkExpectedPropHint hne (mkNot q.appArg!))).intro1P
              let g' ← try g'.clear h catch _ => pure g'
              return ← absorb g' h'
  if let some (_, a, b) := P.eq? then
    if (a.isFVar && !b.containsFVar a.fvarId!) || (b.isFVar && !a.containsFVar b.fvarId!) then
      if let some g ← (observing? (m := MetaM) (subst g h) : MetaM _) then return ← renorm g none
  let some g ← renorm g (some h) | return none
  let some g ← compact g h | return some g
  -- an input whose bounds have met is known
  let eq? ← g.withContext do
    for d in (← getLCtx).decls.toList.reduceOption.reverse.take 3 do
      if d.type.isAppOfArity ``LE.le 4 then
        for x in [d.type.appFn!.appArg!, d.type.appArg!] do
          if x.isAppOfArity ``BitVec.toNat 2 && x.appArg!.isFVar then
            if let (some (n, f1), some (m, f2)) ← boundsOf x.appArg! then
              if n == m then
                let v := mkApp2 (mkConst ``BitVec.ofNat) x.appFn!.appArg! (mkNatLit n)
                return some (← mkEq x.appArg! v, mkAppN (mkConst ``eq_of_bounds) #[x.appFn!.appArg!, mkNatLit n, x.appArg!, mkFVar f1, mkFVar f2])
    return none
  let some (q, h) := eq? | return some g
  let (h, g) ← (← g.assert `h q h).intro1P
  absorb g h
where
  renorm (g : MVarId) (h? : Option FVarId) : X (Option MVarId) := g.withContext do
    let some w := wp? (← instantiateMVars (← g.getType)).consumeMData | return some g
    let c ← read
    let mut ctx := c.sctx
    let mut key : Option Expr := none
    if let some h := h? then
      let ts ← ({} : SimpTheorems).add (.fvar h) #[] (mkFVar h)
      ctx := ctx.setSimpTheorems (ctx.simpTheorems.push ts)
      let P ← instantiateMVars (← h.getType)
      if let some (_, a, b) := P.eq? then
        if (wordLit? b).isSome || b.isAppOf ``BitVec.ofNat then key := some a
      -- nothing to rewrite
      let hit (e : Expr) : Bool := (e.find? fun t => t.isAppOfArity ``ite 5 || some t == key).isSome
      unless hit w.r || hit w.f || hit w.C do return some g
    let dos (e : Expr) : MetaM (Expr × Expr) := do
      let (r, _) ← simp e ctx c.procs
      return (r.expr, ← r.getProof)
    let (r', hr) ← dos w.r
    let (f', hf) ← match w.f.getAppFnArgs with
      | (``subFlags, #[a, b, _]) =>
        let (a', ha) ← dos a; let (b', hb) ← dos b
        pure (mkApp3 (mkConst ``subFlags) a' b' (wSub a' b'), mkApp6 (mkConst ``subFlags_congr) a a' b b' ha hb)
      | _ => pure (w.f, ← mkEqRefl w.f)
    let (C', hC) ← dos w.C
    let w' := { w with r := r', f := f', C := C' }
    let m ← mkFreshExprSyntheticOpaqueMVar w'.expr
    g.assign (← mkNamed ``WP.cast [(`E, w.E), (`G, w.G), (`r, w.r), (`pc, w.pc), (`f, w.f), (`it, w.it), (`C, w.C), (`Q, w.Q),
      (`r', r'), (`f', f'), (`C', C'), (`hr, hr), (`hf, hf), (`hC, hC), (`h, m)])
    return some m.mvarId!

/-- Facts without variables: a true one says nothing and goes, a false one ends the path (`none`). -/
def dropClosed (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let mut g := g
  for d in (← getLCtx).decls.toList.reduceOption.reverse do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if !t.hasFVar && !t.hasMVar && (← isProp t) then
      if t != mkConst ``True then
        if let some h ← observing? (if t.isConstOf ``False then return mkConst ``not_false else decideChecked (mkNot t)) then
          g.withContext do g.assign (← mkFalseElim (← g.getType) (mkApp h d.toExpr))
          return none
      if let some g' ← observing? (g.clear d.fvarId) then g := g'
  return g

/-- A contradiction between the facts. -/
def refuteFacts (full : Bool := true) : Y (Option Expr) := do
  let mut facts : Std.HashMap Expr Expr := {}
  let mut hyps := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← isProp t do continue
    if t.isAppOf ``Env.Ok || t.isAppOf ``Again || t.isForall && !t.isArrow then continue
    if t.isConstOf ``False then return some d.toExpr
    -- an equation of literals inside may settle the fact around it: a false one ends the path
    if (t.find? fun e => e.isAppOfArity ``Eq 3 && (wordLit? e.appArg!).isSome && (wordLit? e.appFn!.appArg!).isSome).isSome then
      let cx ← readThe Cx
      let r := (← simp t cx.sctx cx.procs).1
      if r.expr.isConstOf ``False then
        return some (← match r.proof? with | some p => mkEqMP p d.toExpr | none => pure (mkExpectedPropHint d.toExpr r.expr))
    facts := facts.insert t d.toExpr
    hyps := hyps.push d.toExpr
  for (t, h) in facts do
    if let some p := t.not? then
      if let some h' := facts[p]? then return some (mkApp h h')
  let small ← smallBounds
  for x in hyps.toList.reverse.take 4 do
    let t ← instantiateMVars (← inferType x)
    if let some h ← truthProve (mkNot t) (hyps.filter (· != x)) (boundOf small) 14 true then return some (mkApp h x)
  if full then omegaProve (mkConst ``False) else return none

/-- Equations of words that hold for every value, such as `n - (n - 1) = 1`, which the end of a loop leaves behind once its index is known. They say
nothing, and each remainder in them is one more case for linear arithmetic. -/
def dropIdentities (g : MVarId) : X MVarId := g.withContext do
  let cx ← read
  let mut g := g
  for d in (← getLCtx).decls.toList.reduceOption.reverse do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some (_, a, _) := t.eq? | continue
    unless (← widthOf? a).isSome do continue
    if (← simp t cx.sctx cx.procs).1.expr.isConstOf ``True then
      if let some g' ← observing? (m := MetaM) (g.clear d.fvarId) then g := g'
  return g

/-- Split a goal as the failed step asks. Empty array: no split possible. -/
def splitFor (g : MVarId) (wt : Want) : X (Option (Array MVarId)) := g.withContext do
  match wt with
  | .cond p =>
    let (s1, s2) ← g.byCases p `h
    let a ← absorb s1.mvarId s1.fvarId
    let b ← absorb s2.mvarId s2.fvarId
    return some (a.toArray ++ b.toArray)
  | .vars xs =>
    let small ← smallBounds
    for x in xs do
      let cands := match small[x]? with
        | some k => if k ≤ 7 then [(2 ^ k, false)] else none.toList
        | none => []
      for (n, top) in if !cands.isEmpty then cands else [(2, false), (4, false), (8, false), (16, false), (16, true), (24, false), (40, false), (72, false)] do
        let nat ← mkAppM ``BitVec.toNat #[x]
        let some w := (← whnfR (← inferType x)).getAppArgs[0]? | continue
        let some wn := w.nat? <|> natLit? w | continue
        let base := if top then 2 ^ wn - n else 0
        if top && wn < 16 then continue
        let ok ← if !cands.isEmpty then (do
            let some (_, h) ← boundOf small (← mkAppM ``BitVec.toNat #[x]) | return none
            return some h : MetaM (Option Expr)) else pure none
        let (ok, _) ← if ok.isSome then pure (ok, #[]) else (omegaProve (← if top then mkAppM ``LE.le #[mkNatLit base, nat] else mkAppM ``LT.lt #[nat, mkNatLit n])).run #[]
        if ok.isSome then
          let mut out := #[]
          let mut g := g
          -- bounds that are known already
          let (lo, hi) ← if top then pure (none, none) else boundsOf x
          let from_ := (lo.map (·.1)).getD 0
          let to_ := min n ((hi.map (·.1 + 1)).getD n)
          for k in [from_:to_] do
            let lit := mkApp2 (mkConst ``BitVec.ofNat) w (mkNatLit (base + k))
            let p ← mkEq x lit
            let (d, _) ← g.withContext ((decideP p).run #[])
            match d with
            | .no hp =>
              let (_, g') ← (← g.assert `hne (mkNot p) (← g.withContext (mkAppM ``of_eq_false #[hp]))).intro1P
              g := g'
              continue
            | _ => pure ()
            let (s1, s2) ← g.byCases p `h
            if let some a ← absorb s1.mvarId s1.fvarId then
              if let some a ← dropClosed a then out := out.push a
            g := s2.mvarId
          -- the rest is impossible
          g.withContext do
            let (h, _) ← refuteFacts.run #[]
            let some h := h | throwError "enumeration of {x} is not complete"
            g.assign (← mkFalseElim (← g.getType) h)
          return some out
    return none
  | .bounds t =>
    let some w ← widthOf? t | return none
    let x := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) t
    let low (n : Nat) : X (Option Expr) := return (← (omegaProve (leE (mkNatLit n) x)).run #[]).1
    let high (n : Nat) : X (Option Expr) := return (← (omegaProve (leE x (mkNatLit n))).run #[]).1
    let (lo0, hi0) ← boundsOf t
    let mut g := g
    if hi0.isNone then
      let mut best := (2 ^ w - 1, mkExpectedPropHint (← mkAppM ``Nat.le_sub_one_of_lt #[← mkAppM ``BitVec.isLt #[t]]) (leE x (mkNatLit (2 ^ w - 1))))
      if let some h ← high 1024 then
        best := (1024, h)
        let mut a := 0  -- too small, as far as known
        for _ in [0:10] do
          if a + 1 ≥ best.1 then break
          let m := (a + best.1) / 2
          match ← high m with
          | some h => best := (m, h)
          | none => a := m
      g := (← (← g.assert `hbnd (leE x (mkNatLit best.1)) best.2).intro1P).2
    if lo0.isNone then
      let mut best := (0, mkExpectedPropHint (← mkAppM ``Nat.zero_le #[x]) (leE (mkNatLit 0) x))
      let mut top := 1
      for _ in [0:10] do
        match ← low top with
        | some h => best := (top, h); top := 2 * top
        | none => break
      for _ in [0:10] do
        if best.1 + 1 ≥ top then break
        let m := (best.1 + top) / 2
        match ← low m with
        | some h => best := (m, h)
        | none => top := m
      g := (← (← g.assert `hbnd (leE (mkNatLit best.1) x) best.2).intro1P).2
    return some #[g]

/-- Words in the exponents of the facts: `omega` can't use such a fact before they are known. -/
def exponents : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let ty ← instantiateMVars d.type
    let mut todo := #[ty]
    let mut n := 0
    while !todo.isEmpty && n < 2000 do
      let e := todo.back!; todo := todo.pop; n := n + 1
      if let .app .. := e then
        if e.isAppOfArity ``HPow.hPow 6 && !e.hasLooseBVars then
          for x in ← smallVars e.appArg! do unless out.contains x do out := out.push x
        todo := todo ++ e.getAppArgs
  return out

/-- Prove a goal as a theorem of its own. What was built on the way is given back to the memory, and the kernel starts with
empty caches. -/
def isolated (g : MVarId) (act : MVarId → X Unit) : X Unit := do
  let saved ← Meta.saveState
  let nat := (← get).nat
  let st ← get
  act g
  let ty ← instantiateMVars (← g.getType)
  let h ← instantiateMVars (mkMVar g)
  if h.hasMVar || h.hasSorry then throwError "open goals"
  -- equal parts are one object from here on: comparing them again and again took most of the time for long memories
  let (ty, h) := ShareCommon.shareCommon' (ty, h)
  let h ← g.withContext <| auxThm "path" ty h
  let env ← getEnv
  let tasks := (← getThe Core.State).snapshotTasks
  saved.restore
  setEnv env
  -- the kernel checks the theorem in one of these tasks, which also holds its error if there is one
  modifyThe Core.State fun s => { s with snapshotTasks := tasks }
  -- what this path has learnt about loops is not for the next one, or the result would depend on which paths run in the other thread
  modify fun s => { s with nat := nat, unroll := st.unroll, opens := st.opens, due := st.due, passed := st.passed, hopeless := st.hopeless, retry := st.retry, retries := st.retries, atHead := st.atHead, longTab := st.longTab }
  g.assign h

/-- Add the constant `n` of other environments, and all that it needs. The kernel checks each of them here. -/
partial def adopt (srcs : Array Environment) (n : Name) : CoreM Unit := do
  if (← getEnv).contains n then return
  let some info := srcs.findSome? fun e => e.find? n | throwError "unknown constant {n}"
  for c in info.getUsedConstantsAsSet do adopt srcs c
  match info with
  | .thmInfo v => addDecl (.thmDecl v)
  | .defnInfo v => addDecl (.defnDecl v)
  | _ => throwError "constant {n}"

/-- Wait for the thread, have the kernel check its theorems here, and let go of its environment. -/
def Job.collect (cx : Cx) (j : Job) : CoreM Unit := do
  let some t ← j.task.get | return
  j.task.set none
  cx.running.set none
  match ← IO.wait t with
  | .ok (h, env) =>
    for c in h.getUsedConstants do
      (cmLog fun _ => return s!"{← IO.monoMsNow} adopt {c}").run'
      adopt #[env] c
    j.proof.set (some h)
  | .error e => throw e

/-- Stop the thread of a run that has failed and wait until it has: its theorems, its error and its memory are not for the next run. -/
def stopThread (cx : Cx) (ex : Exception) : CoreM Unit := do
  cx.failed.modify (·.or (some ex))
  if let some j ← cx.running.get then
    if let some t ← j.task.get then discard <| IO.wait t
    j.task.set none
  cx.running.set none

/-- Prove `g` in a thread of its own if none is running, otherwise here. The result is the action that waits for the proof and assigns
`g`. The thread leaves out the kernel; `adopt` has the kernel check its theorems in the main thread. A thread starts no other one. -/
def forked (g : MVarId) (act : MVarId → X Unit) : X (X Unit) := do
  let here : X (X Unit) := do isolated g act; return pure ()
  if (← get).inThread then return ← here
  let cx ← read; let es ← get
  if let some j ← cx.running.get then
    let some t ← j.task.get | throwError "path without a thread"
    unless ← IO.hasFinished t do return ← here
    j.collect cx
  let mc ← readThe Meta.Context; let ms ← getThe Meta.State
  let body (_ : Unit) : CoreM (Expr × Environment) := do
    let run : MetaM (Expr × Environment) := do
      let _ ← ((isolated g act).run cx).run { es with inThread := true }
      return (← instantiateMVars (mkMVar g), ← getEnv)
    try withOptions (fun o => o.setBool `debug.skipKernelTC true) (run.run' mc ms)
    catch ex => cx.failed.modify (·.or (some ex)); throw ex
  let f ← Core.wrapAsync body (← readThe Core.Context).cancelTk?
  let j : Job := { task := ← IO.mkRef (some (← EIO.asTask (f ()))), proof := ← IO.mkRef none }
  cx.running.set (some j)
  return do
    j.collect cx
    let some h ← j.proof.get | throwError "path without a proof"
    g.assign h

/-- Four bytes that are the digits of a sum, as one word. -/
theorem le4_more (b0 b1 b2 b3 : Byte) (r : Nat) : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * r))) =
    (b3 ++ b2 ++ b1 ++ b0 : BitVec 32).toNat + 4294967296 * r := by
  have := tn_app (b3 ++ b2 ++ b1) b0; have := tn_app (b3 ++ b2) b1; have := tn_app b3 b2
  simp only [Nat.reducePow] at *; omega
theorem le4_end (b0 b1 b2 b3 : Byte) : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) =
    (b3 ++ b2 ++ b1 ++ b0 : BitVec 32).toNat := by
  have := tn_app (b3 ++ b2 ++ b1) b0; have := tn_app (b3 ++ b2) b1; have := tn_app b3 b2
  simp only [Nat.reducePow] at *; omega

/-- `omegaProve` after groups of four bytes were replaced by words. If a byte of such a group also occurs alone, as in code that loads
a word byte by byte or multiplies its halves, a word of its own would know nothing about that byte: then the claim is first tried as it
stands, in bytes. -/
def omegaWords (p : Expr) : Y (Option Expr) := do
  -- `x` as `b.toNat + 256 * r`
  let digit (x : Expr) : Option (Expr × Expr) :=
    match x.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, m]) =>
      match a.getAppFnArgs, m.getAppFnArgs with
      | (``BitVec.toNat, #[w, b]), (``HMul.hMul, #[_, _, _, _, k, r]) => if w.nat? == some 8 && k.nat? == some 256 then some (b, r) else none
      | _, _ => none
    | _ => none
  let last (x : Expr) : Option Expr := match x.getAppFnArgs with
    | (``BitVec.toNat, #[w, b]) => if w.nat? == some 8 then some b else none
    | _ => none
  let fold? (x : Expr) : Option Expr := do
    let (b0, x) ← digit x; let (b1, x) ← digit x; let (b2, x) ← digit x
    match digit x with
    | some (b3, r) => return mkAppN (mkConst ``le4_more) #[b0, b1, b2, b3, r]
    | none => return mkAppN (mkConst ``le4_end) #[b0, b1, b2, ← last x]
  let mut q := p
  let mut pr ← mkEqRefl p
  for _ in [0:20] do
    let some x := q.find? fun x => !x.hasLooseBVars && (fold? x).isSome | break
    let some h := fold? x | break
    let f ← withLocalDeclD `x (mkConst ``Nat) fun y => mkLambdaFVars #[y] (q.replace fun t => if t == x then some y else none)
    let h ← mkCongrArg f h
    let some (_, _, r) := (← instantiateMVars (← inferType h)).eq? | break
    let r := r.headBeta
    pr ← mkEqTrans pr (mkExpectedPropHint h (← mkEq q r))
    q := r
  let isB (e : Expr) : Bool := (e.isFVar || e.isAppOf ``List.getD)
  let four (e : Expr) : Bool :=
    match e.getAppFnArgs with
    | (``HAppend.hAppend, #[_, _, _, _, abc, d]) => isB d && (match abc.getAppFnArgs with
      | (``HAppend.hAppend, #[_, _, _, _, ab, c]) => isB c && (match ab.getAppFnArgs with
        | (``HAppend.hAppend, #[_, _, _, _, a, b]) => isB a && isB b
        | _ => false)
      | _ => false)
    | _ => false
  -- whether a byte of the word `w` also occurs outside of it (code that loads byte by byte, or uses halves of a word)
  let lone (e w : Expr) : Bool :=
    let abc := w.getAppArgs[4]!; let ab := abc.getAppArgs[4]!
    let bs := #[ab.getAppArgs[4]!, ab.getAppArgs[5]!, abc.getAppArgs[5]!, w.getAppArgs[5]!]
    ((e.replace fun t => if t == w then some (mkNatLit 0) else none).find? fun t => bs.contains t).isSome
  let rec go (e : Expr) (fuel : Nat) (k : Expr → Y (Option Expr)) : Y (Option Expr) := do
    match fuel, e.find? four with
    | fuel + 1, some w =>
      let ty ← inferType w
      withLocalDeclD `W ty fun x => do
        let some h ← go (e.replace fun t => if t == w then some x else none) fuel k | return none
        return some (mkApp (← mkLambdaFVars #[x] h) w)
    | _, _ => k e
  let anyLone : Bool := Id.run do
    let mut seen : Array Expr := #[]
    for _ in [0:20] do
      let some w := q.find? fun t => four t && !seen.contains t | break
      if lone q w then return true
      seen := seen.push w
    return false
  if anyLone then
    if let some h ← omegaProve p then return some h
  let some h ← go q 20 omegaProve | return none
  return some (mkApp4 (mkConst ``Eq.mpr [0]) p q pr (mkExpectedPropHint h q))
/-- Whether the run can come from `from_` to `to_`, read off the code alone: branches both ways, and calls as if they returned. A jump to an
address that the code doesn't state ends the way, and so does an address in `ends`. At most 500 instructions. -/
def reaches (from_ to_ : Nat) (ends : List Nat) : X Bool := do
  let mut todo := [from_]; let mut seen : Std.HashSet Nat := {}
  for _ in [0:500] do
    let a :: rest := todo | return false
    todo := rest
    if ends.contains a then continue
    if a == to_ then return true
    if seen.contains a then continue
    seen := seen.insert a
    let some (i, len) := ← peek a | continue
    let next := a + len
    match i with
    | .b c d => todo := (a + 4 + d.toNat) % 2 ^ 32 :: (if c matches .al then todo else next :: todo)
    | .cbz _ _ d => todo := (a + 4 + d.toNat) % 2 ^ 32 :: next :: todo
    | .bx .. | .tb .. | .ldm _ _ _ _ true => pure ()
    | _ => todo := next :: todo
  return false

/-- The paths of a split at `a`, with the one last that this thread keeps: a path that can come back to `a` is the start of the paths that
are still to come, and the next split can use the other thread again. If it ran in there, this thread would do one short path and wait.
In a loop with a summary it is the other way round: a path that comes to the head of the loop ends there. -/
def longLast (a : Nat) (gs : Array MVarId) : X (Array MVarId) := do
  let back ← gs.mapM fun g => do
    let some w := wp? (← instantiateMVars (← g.getType)).consumeMData | return false
    let some pc := wordLit? w.pc | return false
    if pc == a then return false
    let mut heads := []
    for d in (← g.getDecl).lctx do
      if !d.isImplementationDetail && d.type.isAppOfArity ``Again 3 then
        if let some h := natLit? d.type.getAppArgs[0]! then heads := h :: heads
    reaches pc a heads
  let k := back.zipIdx.foldl (fun k (b, i) => if b then some i else k) none
  let some k := k | return gs
  return (gs.zipIdx.filter (·.2 != k)).map (·.1) ++ #[gs[k]!]

/-- What one instruction made of a path. -/
inductive Stepped where
  /-- at the return address of the function -/
  | stop
  /-- the facts exclude this path -/
  | closed
  | next (gs : Array MVarId)

/-- One instruction: the rule, the new facts, and a case split where the rule asks for one. -/
partial def stepPaths (g : MVarId) (w : WPv) : X Stepped := do
  -- the lemma about the instruction must outlive a failed step
  if let some a := wordLit? w.pc then discard <| site a
  let saved ← Meta.saveState
  let nst := (← get).steps; cmLog fun _ => return s!"{← IO.monoMsNow} pc {(wordLit? w.pc).getD 0} steps {nst}"
  modify fun s => { s with want := none, fresh := #[], loops := true, tabOpen := false }
  let res : Except MessageData (Option (Array MVarId)) ← (try return .ok (← stepWP g w) catch ex => return .error ex.toMessageData)
  modify fun s => { s with loops := false }
  match res with
  | .ok none => return .stop
  | .ok (some new) =>
    let fresh := (← get).fresh
    let mut new' := #[]
    for g in new do
      match fresh.find? (·.1 == g) with
      | none => new' := new'.push g
      | some (_, h) => if let some g ← absorb g h then new' := new'.push g
    return .next new'
  | .error msg =>
    let st ← get
    saved.restore
    set { st with want := none }
    let new? ← match st.want with
      | none => pure none
      | some wt => splitFor g wt
    match new? with
    | some new => return .next new
    | none =>
      -- a path that is not possible
      let (h?, _) ← g.withContext (refuteFacts.run #[])
      match h? with
      | some h => g.withContext do g.assign (← mkFalseElim (← g.getType) h)
                  return .closed
      | none =>
        if let some new ← splitFor g (.vars (← g.withContext exponents)) then return .next new
        -- a load from a table at an index that has no bound yet, and no small input to split: once more with the rule for long tables
        if st.tabOpen && !st.tabLong then
          modify fun s => { s with tabLong := true }
          try return ← stepPaths g w finally modify fun s => { s with tabLong := false }
        throwError "at {w.pc}: {msg}\n{← ppGoal g}"

/-- Whether the code at `a` is a small routine without loops, calls and memory accesses other than its own `push` and `pop`: at most 64
instructions, every way through them ends in a return. The result of such a routine is a function of its arguments. -/
def leafRoutine (a : Nat) : X Bool := do
  let img := (← read).image
  let mut seen : Std.HashSet Nat := {}
  -- depth first, with the instructions that the current way has passed: one of them again is a loop
  let mut todo : Array (Nat × List Nat) := #[(a, [])]
  let mut n := 0
  while !todo.isEmpty do
    let (a, way) := todo.back!; todo := todo.pop
    if way.contains a then return false
    n := n + 1
    if n > 4096 then return false
    seen := seen.insert a
    if seen.size > 64 then return false
    let some (i, len) := instr img (BitVec.ofNat 32 a) | return false
    let nxt := a + len.toNat
    match i with
    | .nop | .alu .. | .mov .. | .mvn .. | .test .. | .shift .. | .un .. | .ext .. | .mul .. => todo := todo.push (nxt, a :: way)
    | .stm rn wb db _ => if rn == 13 && wb && db then todo := todo.push (nxt, a :: way) else return false
    | .ldm rn wb db _ pc =>
      unless rn == 13 && wb && !db do return false
      unless pc do todo := todo.push (nxt, a :: way)
    | .bx rm => unless rm == 14 do return false
    | .b c d =>
      let t := (BitVec.ofNat 32 a + 4 + d).toNat
      todo := todo.push (t, a :: way)
      unless c matches .al do todo := todo.push (nxt, a :: way)
    | _ => return false
  return true

/-- Run the paths of a called routine up to its return. A goal that is back at `ret` with the stack pointer of the call is kept in `kept`
and not run further. -/
partial def toReturn (ret : Nat) (sp : Expr) (fuel : IO.Ref Nat) (kept : IO.Ref (Array MVarId)) (g : MVarId) : X Unit := do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let some w := wp? ty | throwError "call: no state"
  let some a := wordLit? w.pc | throwError "call: jump"
  if a == ret then
    unless w.r.isAppOfArity ``regs 16 && w.r.getAppArgs[13]! == sp do throwError "call: stack"
    kept.modify (·.push g)
    return
  if ← fuel.modifyGet fun n => (n == 0, n - 1) then throwError "call: too long"
  match ← stepPaths g w with
  | .stop => throwError "call: end of the function"
  | .closed => return
  | .next new => for g in new do toReturn ret sp fuel kept g

/-- `v.toNat = x.clz.toNat` from the facts of this path: the word `v` is the count of leading zeros of `x`. The facts bound `x` between
two neighbouring powers of two (`clz_of_range`), or below 1 (`clz_of_zero`). If they leave the highest bit open, as on a path for both
0 and 1, each of the two cases is proved. With a `hint` only that count is tried. -/
partial def clzEq (x v : Expr) (hint : Option Nat) (fuel : Nat := 2) : X (Option Expr) := do
  let xn ← mkAppM ``BitVec.toNat #[x]
  let prove (p : Expr) : X (Option Expr) := do return (← (omegaProve p).run #[]).1
  let below (j : Nat) : X (Option Expr) := do prove (← mkAppM ``LT.lt #[xn, mkNatLit (2 ^ j)])
  -- with the highest set bit at `j - 1`
  let top (j : Nat) (h2 : Expr) : X (Option Expr) := do
    let (n, hc?) ← (do
      if j == 0 then return (32, some (mkApp2 (mkConst ``clz_of_zero) x h2))
      let some h1 ← prove (← mkAppM ``LE.le #[mkNatLit (2 ^ (j - 1)), xn]) | return (0, none)
      let k := 32 - j
      return (k, some (mkAppN (mkConst ``clz_of_range) #[x, mkNatLit k, mkNatLit (2 ^ (j - 1)), mkNatLit (2 ^ j), boolRfl, boolRfl, boolRfl, h1, h2])) : X (Nat × Option Expr))
    let some hc := hc? | return none
    let goal ← mkEq (← mkAppM ``BitVec.toNat #[v]) (mkNatLit n)
    -- a result without variables is evaluated; any other is for the linear solver
    let hv? ← if v.hasFVar then prove goal else observing? (m := MetaM) (decideChecked goal)
    let some hv := hv? | return none
    return some (← mkEqTrans hv (← mkEqSymm hc))
  if let some k := hint then
    if k > 32 then return none
    let some h2 ← below (32 - k) | return none
    return ← top (32 - k) h2
  -- the smallest power of two that `x` is known to be below
  let mut lo := 0; let mut hi := 32
  let mut h2? : Option Expr := none
  while lo < hi do
    let mid := (lo + hi) / 2
    match ← below mid with
    | some h => hi := mid; h2? := some h
    | none => lo := mid + 1
  let j := lo
  let some h2 ← (match h2? with | some h => pure (some h) | none => below j) | return none
  if let some h ← top j h2 then return some h
  if j == 0 || fuel == 0 then return none
  -- the facts leave bit `j - 1` open: one proof for each case
  let p := mkNatLit (2 ^ (j - 1))
  let side (ty : Expr) : X (Option Expr) := withLocalDeclD `h ty fun h => do
    let some pf ← clzEq x v none (fuel - 1) | return none
    return some (← mkLambdaFVars #[h] pf)
  let some a ← side (← mkAppM ``LT.lt #[xn, p]) | return none
  let some b ← side (← mkAppM ``GE.ge #[xn, p]) | return none
  return some (← mkAppM ``Or.elim #[mkApp2 (mkConst ``Nat.lt_or_ge) xn p, a, b])

/-- Where two terms first differ: the way down by argument numbers and the two heads, in plain words for a log. -/
partial def firstDiff (a b : Expr) : String :=
  let head (e : Expr) : String := match e.getAppFn with
    | .const n _ => (n.toString.splitOn ".").getLast!
    | .fvar _ => "variable"
    | .lit (.natVal n) => toString n
    | _ => "term"
  if a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
    match (a.getAppArgs.zip b.getAppArgs).findIdx? fun (x, y) => x != y with
    | some i => s!"{i} " ++ firstDiff a.getAppArgs[i]! b.getAppArgs[i]!
    | none => "nowhere"
  else s!"{head a} with {a.getAppNumArgs} against {head b} with {b.getAppNumArgs}"

/-- A call of a small routine without loops and memory accesses (`leafRoutine`), whose paths differ at the return only in the result, in r1 to
r3 and r12 and in the flags. If the result is on every path the same value, or on every path the count of leading zeros of the argument, the
rest of the function is proved once, for that result and for any value of those registers and flags, as a theorem of its own, and each path
of the routine ends with it. Without this the paths of the routine are multiplied by those of everything after it.
What the paths knew about the result, and what they left in those registers, is lost for the rest: a 64-bit result has its upper half in r1, and
a caller in assembly may read any of them. So a goal can stay open that is proved path by path, and this is only used in a run of its own
(`otherRun`). `ret` is the return address. `false`: nothing was done, and the call is run as any other instruction. -/
def joinCall (cont : MVarId → X Unit) (g : MVarId) (w : WPv) (a len : Nat) (d : Word) : X Bool := do
  unless w.r.isAppOfArity ``regs 16 do return false
  let st ← get
  if st.probing then return false
  let ret := a + len
  let t := (BitVec.ofNat 32 a + 4 + d).toNat
  if st.noJoin.contains t then return false
  unless ← leafRoutine t do
    modify fun s => { s with noJoin := t :: s.noJoin }
    return false
  let saved ← Meta.saveState
  let giveUp (why : MessageData) : X Unit := do
    cmLog fun _ => return s!"call not joined: {← why.toString}"
    saved.restore
    set { st with noJoin := t :: st.noJoin }
  let x := w.r.getAppArgs[0]!
  let sp := w.r.getAppArgs[13]!
  -- everything up to the theorem about the rest is an attempt; what the rest of the function throws is not caught here
  let rest? : Option Expr ← (try
    -- the argument under a name of its own: what the routine learns about it on a path (bounds, or its value) then replaces no fact of the caller
    let word := mkApp (mkConst ``BitVec) (mkNatLit 32)
    let named ← g.withContext do
      withLocalDeclD `y word fun y => do
        withLocalDeclD `hy (← mkEq y x) fun hy => do
          mkForallFVars #[y, hy] ({ w with r := mkAppN (mkConst ``regs) (#[y] ++ w.r.getAppArgs.extract 1 16) } : WPv).expr
    let m ← g.withContext (mkFreshExprSyntheticOpaqueMVar named)
    g.assign (mkApp2 m x (← g.withContext (mkEqRefl x)))
    let (_, gy) ← m.mvarId!.introN 2
    let some wy := wp? (← instantiateMVars (← gy.getType)).consumeMData | throwError "call: no state"
    let .next #[g1] ← stepPaths gy wy | throwError "call: step"
    let kept ← IO.mkRef #[]
    toReturn ret sp (← IO.mkRef 4000) kept g1
    let ks ← kept.get
    if ks.size < 2 then throwError "call: one path"
    -- the same normal form on every path: a state is only rewritten when a new fact touches it, so equal states can be written differently
    let ks ← ks.mapM fun k => do
      let some k ← absorb.renorm k none | throwError "call: normal form"
      pure k
    let ws ← ks.mapM fun k => do
      let some w := wp? (← instantiateMVars (← k.getType)).consumeMData | throwError "call: no state"
      pure w
    let some w0 := ws[0]? | throwError "call: no path"
    let r0 := w0.r.getAppArgs
    let here := (← g.getDecl).lctx
    for (k, wi) in ks.zip ws do
      unless wi.E == w0.E && wi.G == w0.G && wi.pc == w0.pc && wi.it == w0.it && wi.Q == w0.Q do throwError "call: states differ"
      unless wi.C == w0.C do throwError "call: memory differs at {firstDiff wi.C w0.C}"
      let ri := wi.r.getAppArgs
      for j in ([4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15] : List Nat) do
        unless ri[j]! == r0[j]! do throwError "call: register {j} differs"
      -- the theorem about the rest is stated where the call is: every path must still have what is known there
      let lk := (← k.getDecl).lctx
      unless here.all fun d => lk.contains d.fvarId do throwError "call: a path lost a fact or an input"
    let same := ws.all fun wi => wi.r.getAppArgs[0]! == r0[0]!
    let res := if same then r0[0]! else mkApp2 (mkConst ``BitVec.clz) (mkNatLit 32) x
    let mut eqs := #[]
    let mut ends := #[]
    for (k, wi) in ks.zip ws do
      let v := wi.r.getAppArgs[0]!
      -- what is known about the argument as a number, for the linear solver (an or with 1 is odd)
      let mut k := k
      unless same do
        if let (``HOr.hOr, #[_, _, _, _, a, b]) := x.getAppFnArgs then
          let one ← mkExpectedTypeHint (← mkEqRefl (mkNatLit 1)) (← mkEq (← mkAppM ``BitVec.toNat #[wordLit 1]) (mkNatLit 1))
          let f? ← k.withContext do
            if wordLit? b == some 1 then some <$> mkAppM ``or_one_cases #[a, b, one]
            else if wordLit? a == some 1 then some <$> mkAppM ``one_or_cases #[a, b, one]
            else pure none
          if let some f := f? then
            let (_, k') ← (← k.assert `hx (← k.withContext (inferType f)) f).intro1P
            k := k'
      let h ← k.withContext do
        if same then mkEqRefl v else
          let some h ← clzEq x v (wordLit? v) | do
            cmLog fun _ => return s!"call: the result is not the count of leading zeros of {← ppExpr x} on the path\n{← ppGoal k}"
            throwError "call: the result is not the count of leading zeros on path {eqs.size} of {ks.size}"
          mkAppM ``BitVec.eq_of_toNat_eq #[h]
      eqs := eqs.push h
      ends := ends.push k
    -- the rest of the function for this result, any scratch registers and any flags
    let T ← g.withContext do
      withLocalDeclsD #[(`a1, fun _ => pure word), (`a2, fun _ => pure word), (`a3, fun _ => pure word), (`a12, fun _ => pure word),
          (`fl, fun _ => pure (mkConst ``Flags))] fun xs => do
        let r := mkAppN (mkConst ``regs) (#[res, xs[0]!, xs[1]!, xs[2]!] ++ r0.extract 4 12 ++ #[xs[3]!] ++ r0.extract 13 16)
        mkForallFVars xs ({ w0 with r := r, f := xs[4]! } : WPv).expr
    if T.hasAnyFVar fun f => !here.contains f then throwError "call: the state at the return needs more than the call knows"
    let rest ← g.withContext (mkFreshExprSyntheticOpaqueMVar T)
    for ((k, wi), h) in (ends.zip ws).zip eqs do
      k.withContext do
        let ri := wi.r.getAppArgs
        let inst := mkAppN rest #[ri[1]!, ri[2]!, ri[3]!, ri[12]!, wi.f]
        let hr ← mkAppM ``regs_congr (#[h] ++ (← (ri.extract 1 16).mapM fun e => mkEqRefl e))
        let pf ← mkAppM ``WP.cast #[hr, ← mkEqRefl wi.f, ← mkEqRefl wi.C, inst]
        unless ← isDefEq (← inferType pf) (← k.getType) do throwError "call: the paths do not fit the theorem about the rest"
        k.assign pf
    cmLog fun _ => return s!"call joined: {ks.size} paths, result {if same then "equal" else "leading zeros"}"
    pure (some rest)
  catch ex =>
    if (← (← read).failed.get).isSome then throw ex
    giveUp ex.toMessageData
    pure none)
  let some rest := rest? | return false
  isolated rest.mvarId! fun m => do
    let (_, m) ← m.introN 5
    cont m
  return true

/-- Paths that are proved one by one before `otherRun` is tried. -/
def pathsFirst : Nat := 16
/-- The late run is tried after more than so many paths. Unrolling one loop makes at most `unrollLimit` of them, so if there are more, something else
multiplies the loop. -/
def lateAfter : Nat := unrollLimit

/-- At the end of a path of the run that unrolls. Two other ways to prove the whole goal wait here, each tried once. If it fails, this path goes on as
if nothing had happened. Whichever thread gets here asks: the long branch may be in either.
- `other`: in a function that calls a routine whose paths could be joined, the paths multiply. It is tried after `pathsFirst` of them.
- `lateTry`: unrolling one loop makes at most `unrollLimit` paths. If there are more and a loop with a summary was unrolled, the paths of that loop are multiplied with
  something else, such as a copy of the same bytes back or a case split before the loop. It is tried then. -/
def pathEnd : X Unit := do
  let cx ← read
  let n ← cx.ends.modifyGet fun n => (n + 1, n + 1)
  cmLog fun _ => return s!"{← IO.monoMsNow} path {n} ends"
  let try_ (slot : IO.Ref (Option (IO.Ref (Option Exception) → IO.Ref (Option (Task Unit)) → MetaM Unit))) : X Unit := do
    if let some act ← slot.modifyGet fun a => (a, none) then act cx.failed cx.hold
  if n ≥ pathsFirst && (← get).called.any (·.2) then try_ cx.other
  if n > lateAfter && (← cx.stat.get).unrolled then try_ cx.lateTry

/-- Run all paths, and `finish` each goal at the return address. After a split, each path is a theorem of its own. -/
partial def runAll (finish : MVarId → X Unit) (g : MVarId) : X Unit := do
  if (← get).steps > (← read).maxSteps then throwError "step limit"
  if let some t ← (← read).hold.get then IO.wait t
  if let some ex ← (← read).failed.get then throw ex
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  match wp? ty with
  | none => finish g
  | some w =>
    if (← get).rounds then
      if (← get).named then modify fun s => { s with named := false } else
        if let some a := wordLit? w.pc then
          let head ← isHead a
          if head || (← branches a) then
            let mut g ← nameState g .all
            if head then
              let n := (← get).arrivals.getD a 0
              if n > unrollLimit then throwError "step limit: no end of the rounds in sight"
              modify fun s => { s with arrivals := s.arrivals.insert a (n + 1) }
              let some g' ← advance omegaWords g | return
              g := g'
            modify fun s => { s with named := true }
            return ← runAll finish g
          let g' ← nameState g .inputs
          if g' != g then
            modify fun s => { s with named := true }
            return ← runAll finish g'
    -- loops with an unknown number of iterations
    else if (← get).summ then
      let a? := wordLit? w.pc
      let isIn (h e : Nat) : Bool := match a? with | some a => h ≤ a && a ≤ e | none => false
      if (← get).atHead then modify fun s => { s with atHead := false } else
        if let some (ih, h, e) ← insideLoop? g then
          if a? == some h then return ← closeAny g w ih
          unless isIn h e do
            let (g, eq?) ← leaveLoop g w ih
            match eq? with
            | none => return ← runAll finish g
            | some f => if let some g ← absorb g f then runAll finish (← if (← read).late then dropIdentities g else pure g)
                        return
        modify fun s => { s with unroll := s.unroll.filter fun (h, e) => isIn h e }
        if let some a := a? then
          if let some g ← startAny g w a then
            modify fun s => { s with atHead := true }
            return ← runAll finish g
    else if let (some _, some a) := ((← get).due, wordLit? w.pc) then
      if ← summaryDueAny g w a then
        (← read).stat.modify fun s => { s with tooLong := true }
        throwError "a loop with a summary"
    -- a called routine whose paths meet again at its return
    if let some a := wordLit? w.pc then
      if let some s ← site a then
        if let .bl d := s.i then
          if (← read).join then
            if ← joinCall (runAll finish) g w a s.len d then return
          else
            let t := (BitVec.ofNat 32 a + 4 + d).toNat
            unless (← get).called.any (·.1 == t) do
              let leaf ← leafRoutine t
              modify fun s => { s with called := (t, leaf) :: s.called }
    let new ← match ← stepPaths g w with
      | .stop => finish g; pathEnd; return
      | .closed => return
      | .next new => pure new
    if let #[g] := new then runAll finish g
    else
      let new ← match wordLit? w.pc with
        | some a => longLast a new
        | none => pure new
      if let some a := wordLit? w.pc then
        let n := (← get).opens.getD a 0 + 1
        modify fun s => { s with opens := s.opens.insert a n, due := if s.summ then none else some a }
        (← read).stat.modify fun s => { s with opens := max s.opens n }
      -- the processor has a second core
      let joins ← new.pop.mapM fun g => forked g (runAll finish)
      if let some g := new.back? then isolated g (runAll finish)
      for j in joins do j

/-- The theorem of a run in a thread, with the environment that has its parts and the tasks in which the kernel checks them. -/
abbrev Proved := Expr × Environment × Array (Language.SnapshotTask Language.SnapshotTree)

/-- Seconds for `otherRun`. A function that is proved path by path loses about this time at most: the run stops where Lean next looks for the signal. -/
def otherSeconds : Nat := 90
/-- Seconds for both extra runs together, `otherRun` with joined calls and the late run: a function that is proved path by path loses about this time at
most. The second one gets what the first one has left. -/
def lateSeconds : Nat := 150

/-- `run` in a thread, with the states of Lean as they are here, as another way to prove `g`. If it succeeds, the theorem goes to `found` and
the path that asked ends with an error. `spent` counts the milliseconds of all such runs. If not, or after `seconds` or when `lateSeconds` are spent, nothing is left of it. -/
def otherRun (g : MVarId) (run : MetaM Unit) (found : IO.Ref (Option Proved)) (spent : IO.Ref Nat) (seconds : Nat := otherSeconds) (name : String := "the run with joined calls") : MetaM (IO.Ref (Option Exception) → IO.Ref (Option (Task Unit)) → MetaM Unit) := do
  let mc ← readThe Meta.Context; let ms ← getThe Meta.State
  let body (_ : Unit) : CoreM Proved := do
    let h ← (do run; instantiateMVars (mkMVar g) : MetaM Expr).run' mc ms
    return (h, ← getEnv, (← get).snapshotTasks)
  let stop ← IO.CancelToken.new
  -- started from the state of now, not from that of the path that asks
  let f ← Core.wrapAsync body (some stop)
  return fun failed hold => do
    let t0 ← IO.monoMsNow
    let limit := min (1000 * seconds) (1000 * lateSeconds - (← spent.get))
    if limit == 0 then return
    cmLog fun _ => return s!"{t0} {name} starts"
    let t ← EIO.asTask (f ()) .dedicated
    hold.set (some (t.map fun _ => ()))
    -- the clock has a thread of its own: whoever asks must block in `wait`, or it would hold a worker that the run needs for its own thread
    let _ ← IO.asTask (prio := .dedicated) do
      while !(← IO.hasFinished t) do
        if (← IO.monoMsNow) > t0 + limit || (← failed.get).isSome then stop.set
        IO.sleep 20
    let r ← IO.wait t
    let t1 ← IO.monoMsNow
    spent.modify (· + (t1 - t0))
    match r with
    | .ok r =>
      cmLog fun _ => return s!"{← IO.monoMsNow} {name} has a proof"
      found.set (some r)
      throwError "proved by {name}"
    | .error ex =>
      cmLog fun _ => return s!"{← IO.monoMsNow} {name} fails: {← ex.toMessageData.toString}"

/-- Case split on the shape of the input, given by the parameters. -/
elab "cm_shape" : tactic => do
  startEnv.set (some (← getEnv))
  codeCache.set {}
  backTargets.set none
  provedRounds.set {}
  decidedRounds.set {}
  tableLits.set {}
  startOpen.set false
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let (any, sig) ← match_expr ty with
    | MeetsContract _ sig _ => pure (false, sig)
    | MeetsContractAnyData _ sig _ => pure (true, sig)
    | _ => throwError "not a MeetsContract goal"
  let s ← unsafe evalE (List Param) (mkApp (mkConst ``List [0]) (mkConst ``Param)) (mkApp (mkConst ``Signature.params) sig)
  if any then
    evalTactic (← `(tactic| refine meetsAny_of (by decide) ?_))
    evalTactic (← `(tactic| intro $(mkIdent `fD):ident))
  else evalTactic (← `(tactic| refine meets_of (by decide) ?_))
  evalTactic (← `(tactic| intro $(mkIdent `vs) $(mkIdent `bss) $(mkIdent `as) $(mkIdent `b) $(mkIdent `E) $(mkIdent `r) $(mkIdent `f) $(mkIdent `fS)
     $(mkIdent `hpre) $(mkIdent `hty) $(mkIdent `hlen) $(mkIdent `hE) $(mkIdent `hb) $(mkIdent `hnn) $(mkIdent `hargs) $(mkIdent `hsp) $(mkIdent `hlr)))
  let rfl' := mkIdent `rfl
  let mut k := 0; let mut nr := 0; let mut j := 0
  let nm (base : Name) (j : Nat) : Ident := mkIdent (if j == 0 then base else .mkSimple s!"{base}{j}")
  for p in s do
    let x := mkIdent (.mkSimple s!"x{k}")
    let hty := nm `hty j; let vs' := nm `vs (j + 1); let hty' := nm `hty (j + 1)
    match p with
    | .int 8 _ =>
      evalTactic (← `(tactic| obtain ⟨$(mkIdent (.mkSimple s!"x{k}h")), $x, $vs', $rfl', $hty'⟩ := typed_int8 $hty))
    | .int n _ => evalTactic (← `(tactic| obtain ⟨$x, $vs', $rfl', $hty'⟩ := typed_int $(quote (8 * n)) (by decide) (by decide) $hty))
    | .region _ =>
      let B := mkIdent (.mkSimple s!"B{nr}"); let a := mkIdent (.mkSimple s!"a{nr}")
      evalTactic (← `(tactic| obtain ⟨$B, $(nm `bss (nr + 1)), $rfl', $hty'⟩ := typed_region $hty))
      evalTactic (← `(tactic| obtain ⟨$a, $(nm `as (nr + 1)), $rfl', $(nm `hlen (nr + 1))⟩ := len_cons $(nm `hlen nr)))
      evalTactic (← `(tactic| clear $(nm `hlen nr)))
      nr := nr + 1
    evalTactic (← `(tactic| clear $hty))
    if p matches .int .. then k := k + 1
    j := j + 1
  evalTactic (← `(tactic| obtain ⟨$rfl', $rfl'⟩ := typed_nil $(nm `hty j)))
  evalTactic (← `(tactic| obtain $rfl' := len_nil $(nm `hlen nr)))
  evalTactic (← `(tactic| clear $(nm `hty j) $(nm `hlen nr)))

theorem Env.Ok.bounds {E : Env} {img G} (h : E.Ok img G) : ∀ g ∈ G, g.1.toNat + g.2 < 2 ^ 32 := h.bound

/-- Put the goal of `cm_shape` into the form that the executor works on. -/
elab "cm_init" : tactic => do
  let g ← getMainGoal
  let some w := wp? (noMData (← instantiateMVars (← g.getType))) | throwError "not a WP goal"
  let (imgE, sigE, _) ← g.withContext do
    let hE ← findOk w.E
    let args := (← inferType hE).getAppArgs
    let sg := (args[2]!.getAppArgs)[1]!
    return (args[1]!, sg, ())
  let hE := mkIdent `hE; let hargs := mkIdent `hargs; let hsp := mkIdent `hsp; let hlr := mkIdent `hlr; let hb := mkIdent `hb
  let hnn := mkIdent `hnn; let r := mkIdent `r
  let he ← g.withContext do
    let v ← getConstInfoDefn imgE.constName!
    let some n ← getBitVecValue? v.value.getAppArgs[2]! | throwError "entry"
    let e := wordLit n.2.toNat
    mkExpectedTypeHint (← mkEqRefl e) (← mkEq (mkApp (mkConst ``Image.entry) imgE) e)
  let hd ← g.withContext do
    let lhs := mkApp (mkConst ``Image.data) imgE
    let v ← getConstInfoDefn imgE.constName!
    let d := v.value.getAppArgs[4]!
    mkExpectedTypeHint (← mkEqRefl d) (← mkEq lhs d)
  let g ← g.assert `cm_entry (← inferType he) he
  let (_, g) ← g.intro1P
  let g ← g.assert `cm_data (← inferType hd) hd
  let (_, g) ← g.intro1P
  replaceMainGoal [g]
  let ce := mkIdent `cm_entry; let cd := mkIdent `cm_data
  evalTactic (← `(tactic| simp only [$ce:ident, $cd:ident, segs, conts, contsAny, dataAny, putArgs, place, $(mkIdent sigE.constName!):ident, extend, List.map_nil,
    List.map_cons, List.nil_append, List.cons_append, List.zipWith_cons_cons, List.zipWith_nil_left, List.zipWith_nil_right, List.foldr_cons, List.foldr_nil, Signature.argBytes, slots,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, forall_const, BitVec.setWidth_eq, hi_append, lo_append,
    setWidth_low, setWidth_up, Nat.reduceMul, Nat.reduceLeDiff, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.not_lt_zero, Nat.lt_irrefl] at $hE:ident $hargs:ident $hsp:ident $hb:ident ⊢))
  evalTactic (← `(tactic| simp only [List.mem_cons, List.not_mem_nil, not_or, or_false, not_false_eq_true, and_true, zero_ne] at $hnn:ident))
  evalTactic (← `(tactic| clear $ce $cd))
  evalTactic (← `(tactic| rw [regs_eta $r]))
  evalTactic (← `(tactic| simp only [$hargs:ident, $hsp:ident, $hlr:ident]))
  evalTactic (← `(tactic| clear $hargs $hsp $hlr))
  let hbd := mkIdent `hbd
  evalTactic (← `(tactic| have $hbd := Env.Ok.bounds $hE))
  evalTactic (← `(tactic| simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at $hbd:ident))
  evalTactic (← `(tactic| have $(mkIdent `halign) := align_and $hb (by decide)))
  for k in [0:16] do
    let i := quote k
    evalTactic (← `(tactic| try generalize $r $i = $(mkIdent (.mkSimple s!"r{k}"))))

theorem optForall {α} {x : α} {p : α → Prop} : (∀ y ∈ some x, p y) ↔ p x := by simp
theorem optNone {α} {p : α → Prop} : (∀ y ∈ (none : Option α), p y) := by simp

/-- Contents of a region at the end as a list: explicit for a literal size. -/
def outList (vals : Array Expr) (n m : Expr) : X (Expr × Option Expr) := do
  let some k := natLit? n | return (mkApp2 (mkConst ``mout) n m, none)
  let raw := mkApp2 (mkConst ``mout) n m
  let (l, h) ← absEq (m := X) vals raw fun sub _ => do
    let m := sub m
    let mut bs := []
    for j in [0:k] do
      let some b ← byteAt m j | throwError "byte {j}"
      bs := b :: bs
    let l ← mkListLit (mkApp (mkConst ``BitVec) (mkNatLit 8)) bs.reverse
    return (l, ← mkEqRefl l)
  let r ← sv l
  return (r.expr, some (← mkEqTrans h (← r.getProof)))

theorem outs_nil : List.zipWith (fun (m : Mm) (bs : List Byte) => mout bs.length m) [] [] = [] := rfl

theorem saved_of {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Word} (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7) (h8 : a8 = b8)
    (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11) (h13 : a13 = b13) :
    let r' := regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15; let r := regs b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    r' 4 = r 4 ∧ r' 5 = r 5 ∧ r' 6 = r 6 ∧ r' 7 = r 7 ∧ r' 8 = r 8 ∧ r' 9 = r 9 ∧ r' 10 = r 10 ∧ r' 11 = r 11 ∧ r' 13 = r 13 :=
  ⟨h4, h5, h6, h7, h8, h9, h10, h11, h13⟩

theorem post_of {img g c vs bss r r'} {C' : List Mm} (h1 : r' 4 = r 4 ∧ r' 5 = r 5 ∧ r' 6 = r 6 ∧ r' 7 = r 7 ∧ r' 8 = r 8 ∧ r' 9 = r 9 ∧ r' 10 = r 10 ∧ r' 11 = r 11 ∧ r' 13 = r 13)
    {k : Nat} (hk : img.data.length = k) {ret : BitVec 64} (hr : resR g.result r' = ret)
    {v0 : Word} (h0 : r' 0 = v0) (h2 : ∀ x ∈ g.result, x.1 < 4 → v0 = extend x.1 x.2 ((v0.setWidth (8 * x.1)).setWidth 64)) {outs : List (List Byte)}
    (ho : List.zipWith (fun (m : Mm) bs => mout bs.length m) (C'.drop (k + 1)) bss = outs)
    (h3 : roOk g.params bss (C'.drop (k + 1)))
    (h4 : c.post ⟨vs, bss⟩ ⟨ret, outs⟩ = true) : Post img g c vs bss r r' C' := by
  subst hk hr ho h0
  refine ⟨h1, ?_, h4, h3⟩
  intro x hx hl
  rw [show resR g.result r' = ((r' 0).setWidth (8 * x.1)).setWidth 64 by
    rw [Option.mem_def.1 hx]; obtain ⟨n, s⟩ := x
    simp only at hl
    simp only [resR]
    split
    · rename_i h; simp at h
    · rename_i h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
    · rename_i h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl]
  exact h2 x hx hl

theorem outs_cons {m : Mm} {n : Nat} {l : List Byte} {ms : List Mm} {b : List Byte} {bs ls : List (List Byte)} (hn : b.length = n) (h : mout n m = l)
    (h' : List.zipWith (fun (m : Mm) (bs : List Byte) => mout bs.length m) ms bs = ls) :
    List.zipWith (fun (m : Mm) (bs : List Byte) => mout bs.length m) (m :: ms) (b :: bs) = l :: ls := by
  subst hn h h'; rfl

/-- The number of list cells in a term, up to `max`. -/
partial def listCount (e : Expr) (max : Nat) : Nat := Id.run do
  let mut n := 0
  let mut todo := #[e]
  while !todo.isEmpty && n < max do
    let e := todo.back!; todo := todo.pop
    match e with
    | .app f a =>
      if e.isAppOfArity ``List.cons 3 then n := n + 1
      todo := (todo.push f).push a
    | .lam _ _ b _ => todo := todo.push b
    | .letE _ _ v b _ => todo := (todo.push v).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return n

/-- Whether a contract is written with lists of 256 elements or more together. Unfolding it into one term is what `cm_post` would do first. -/
def longContract (cE : Expr) : MetaM Bool := do
  let some c := cE.constName? | return false
  let v ← getConstInfoDefn c
  let some post := v.value.getAppArgs[1]?.bind (·.constName?) | return false
  let cells ← (← ownDefs post).foldlM (init := 0) fun k n => do
    let some v := (← getConstInfo n).value? | return k
    return k + listCount v 256
  return cells ≥ 256

/-- A goal closed without unfolding what the contract computes into one term: that term holds a comparison for every literal of the
contract, and with several hundred of them the kernel could not check a proof about it within the memory limit. In turn:
the only word has few open bits and the goal reads a table of the image at an index of more bits than one table of truth values can hold
(`blockVals`); bounds decide every comparison (`boundsDecide`); and for a contract with a long list, bounds give every number that it
computes (`boundsProve`), or such a number is one value of a table (`cutProve`). -/
def asItStands (g : MVarId) (long : Bool) : MetaM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let hyps := (← getLCtx).foldl (init := #[]) fun (a : Array Expr) d => if d.isImplementationDetail then a else a.push d.toExpr
  let hyps ← hyps.filterM fun h => do
    let t ← instantiateMVars (← inferType h)
    return (← isProp t) && !t.isAppOf ``Env.Ok && !(t.isForall && !t.isArrow)
  let words ← (collectFVars {} ty).fvarIds.filterM fun v => return (tyWidth? (← whnfR (← v.getType))).isSome
  let small ← wordBounds (words.map mkFVar)
  let narrow (e : Expr) : MetaM (Option (Nat × Expr)) := return small[e.appArg!]?
  if let #[v] := (collectFVars {} ty).fvarIds then
    if let some w := tyWidth? (← whnfR (← v.getType)) then
      if (ty.find? fun s => s.isConstOf ``Image.rom).isSome then
        if min w (((small[mkFVar v]?).map (·.1)).getD w) ≤ 22 then
          if let some h ← truthProve ty hyps narrow (maxBits := 22) (blk := true) then
            g.assign (← auxThm "goal by truth table" ty h)
            return true
      else if let some (true, h) ← boundsDecide ty hyps then
        g.assign h
        return true
  unless long do return false
  if let some h ← withDeep (decidedCases ty hyps (boundsProve · hyps)) then
    g.assign h
    return true
  if let some h ← withDeep (decidedCases ty hyps (cutProve · hyps narrow)) then
    g.assign h
    return true
  let some h ← withDeep (decidedCases ty hyps (cutProve · hyps narrow) (nats := true)) | return false
  g.assign h
  return true

/-- Goal at the return address: result, contract, unchanged regions. With `table` at least one of its goals has to close by `asItStands`.
With `late` the rules of `Cx.late` are on. With `rounds` the contract is evaluated from the outside in (`evaluate`), not unfolded as a whole. -/
def postGoal (table : Bool) (late : Bool := false) (rounds : Bool := false) : TacticM Unit := do
  let g ← getMainGoal
  let some w := wp? (noMData (← instantiateMVars (← g.getType))) | throwError "not a WP goal"
  let qa := w.Q.getAppArgs
  let cE := qa[2]!
  let imgV ← getConstInfoDefn qa[0]!.constName!
  let nd := (listElems imgV.value.getAppArgs[4]!).size
  let v ← getConstInfoDefn cE.constName!
  let defs ← ownDefs v.value.getAppArgs[1]!.constName!
  let ids := (#[cE.constName!] ++ defs).map fun n => mkIdent n
  -- explicit outputs
  let ((outs, ho), (ret, hr), h0, hs) ← g.withContext do
    let hE ← findOk w.E
    let cx ← unsafe mkCx (← inferType hE).getAppArgs[1]! late
    let act : X ((Expr × Expr) × (Expr × Expr) × Expr × Expr) := do
      let vals := valuesOf w.r w.f w.C
      let sig := qa[1]!
      let sigD ← delta? sig
      let sigV ← whnfCore (sigD.getD sig)
      let res := sigV.getAppArgs[1]!
      let y0 : Y ((Expr × Expr) × Expr × Expr) := do
        let hr ← evS w (mkApp2 (mkConst ``resR) res w.r)
        let (_, h0) ← evS w (mkApp w.r (toExpr (0 : Reg)))
        let a := w.r.getAppArgs; let b := qa[5]!.getAppArgs
        let mut hs := #[]
        for k in [4, 5, 6, 7, 8, 9, 10, 11, 13] do
          if a[k]! == b[k]! then hs := hs.push (← mkEqRefl a[k]!)
          else
            let r ← sv a[k]!
            if r.expr == b[k]! then hs := hs.push (← r.getProof)
            else
              let some h ← omegaProve (← mkEq (← mkAppM ``BitVec.toNat #[a[k]!]) (← mkAppM ``BitVec.toNat #[b[k]!])) | throwError "r{k} is not restored: {a[k]!}"
              hs := hs.push (← mkAppM ``BitVec.eq_of_toNat_eq #[h])
        return (hr, h0, mkAppN (mkConst ``saved_of) (a ++ b ++ hs))
      let ((hr, h0, hs), _) ← y0.run #[]
      let ms := (listElems w.C).toList.drop (nd + 1)
      let bs := (listElems qa[4]!).toList
      let byteL ← mkAppM ``List #[mkApp (mkConst ``BitVec) (mkNatLit 8)]
      let mut ls ← mkListLit byteL []
      let mut h := mkConst ``outs_nil
      for (m, b) in (ms.zip bs).reverse do
        let len ← mkAppM ``List.length #[b]
        let n := match listLen? b with | some k => mkNatLit k | none => len
        let (l, h1?) ← outList vals n m
        let h1 ← match h1? with | some q => pure q | none => mkEqRefl l
        let hn ← mkExpectedTypeHint (← mkEqRefl n) (← mkEq len n)
        h ← mkAppM ``outs_cons #[hn, h1, h]
        ls ← mkAppM ``List.cons #[l, ls]
      return ((ls, h), hr, h0, hs)
    act.run cx |>.run' {}
  let (g', _) ← g.withContext do
    let m ← mkFreshExprSyntheticOpaqueMVar (mkApp2 w.Q w.r w.C)
    g.assign (← mkNamed ``WP.done [(`E, w.E), (`G, w.G), (`r, w.r), (`f, w.f), (`C, w.C), (`Q, w.Q), (`h, m)])
    return (m.mvarId!, ())
  replaceMainGoal [g']
  let hoS ← g'.withContext <| Term.exprToSyntax ho
  let outsS ← g'.withContext <| Term.exprToSyntax outs
  let hrS ← g'.withContext <| Term.exprToSyntax hr
  let retS ← g'.withContext <| Term.exprToSyntax ret
  let h0S ← g'.withContext <| Term.exprToSyntax h0
  let hsS ← g'.withContext <| Term.exprToSyntax hs
  evalTactic (← `(tactic| refine post_of (k := $(quote nd)) (ret := $retS) (outs := $outsS) $hsS rfl $hrS $h0S ?_ $hoS ?_ ?_))
  let gs ← getUnsolvedGoals
  let mut left := []
  for (g, i) in gs.zipIdx do
    setGoals [g]
    if i == 0 then
      evalTactic (← `(tactic| (first | exact optNone | (simp only [optForall]; decide) | (simp only [optForall]; simp only [extend, Nat.reduceLT, forall_const, Nat.reduceMul, cm_val]))))
    else if i == 1 then
      evalTactic (← `(tactic| (first | exact True.intro | (simp only [roOk, List.drop_succ_cons, List.drop_zero, List.length_nil, List.length_cons, forall_const, reduceCtorEq, false_implies, Mm.get, implies_true, and_true, Nat.zero_add, Bool.true_eq_false]))))
    left := left ++ (← getUnsolvedGoals)
  setGoals left
  if table then
    let long ← longContract cE
    let open_ ← left.filterM fun g => return !(← asItStands g long)
    if open_.length == left.length then throwError "no goal about a long table"
    if open_.isEmpty then return
    setGoals open_
  if rounds then
    let some (ctx, procs) ← roundSet.get | throwError "no simp set for the contract"
    let mut open_ := []
    for g in left do
      let imgE := qa[0]!
      let (T, h) ← g.withContext do openContract (← instantiateMVars (← g.getType)) (← roundRecs.get)
      let g ← g.replaceTargetEq T h
      let r ← g.withContext do
        ((evaluate omegaWords (← instantiateMVars (← g.getType)) ctx procs).run (← unsafe mkCx imgE)).run' { rounds := true }
      if r.expr.isConstOf ``True then g.assign (← g.withContext do mkOfEqTrue (← r.getProof))
      else
        let g ← g.replaceTargetEq r.expr (← g.withContext r.getProof)
        -- the tests of the path have done their work: what is left is about the last round
        let vs := (collectFVars {} r.expr).fvarSet
        let old ← g.withContext do
          return (← visibleFacts).filter fun d => !(collectFVars {} d.type).fvarIds.all vs.contains
        let g ← old.foldlM (fun g d => g.tryClear d.fvarId) g
        cmLog fun _ => return s!"goal by rounds: {← ppGoal g}"
        open_ := g :: open_
    setGoals open_.reverse
    return
  evalTactic (← `(tactic| any_goals simp [-BitVec.toInt_setWidth, -BitVec.toInt_srem, -BitVec.toInt_add, -BitVec.toInt_sub, -BitVec.toInt_ushiftRight, hi_append, lo_append, -BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, -BitVec.toNat_setWidth, -BitVec.toNat_append, -BitVec.toNat_and, -BitVec.toNat_or, -BitVec.toNat_xor, -BitVec.toNat_not, -BitVec.toNat_shiftLeft, -BitVec.toNat_ushiftRight, -BitVec.toNat_add, -BitVec.toNat_sub, -BitVec.toNat_neg, -BitVec.toNat_mul, -BitVec.extractLsb'_toNat, linAdd, linSub, litFirst, msbLit, extApp, setApp, shrApp, -List.getD_eq_getElem?_getD, -List.headD_eq_head?_getD, List.getD_cons_zero, List.getD_cons_succ, $[$ids:ident],*, cm_val, cm_post, slice, le]))

elab "cm_post" : tactic => postGoal false
/-- `cm_post` in the run with the rules of `Cx.late`. -/
elab "cm_post_late" : tactic => postGoal false (late := true)
/-- `cm_post` for the run by rounds. -/
elab "cm_post_rounds" : tactic => postGoal false (rounds := true)
/-- `cm_post` for a path that reads a long table of the image, or for one that `cm_post` and `cm_solve` leave open. -/
elab "cm_post_table" : tactic => postGoal true

theorem all_getD {l : List Byte} {P : Byte → Prop} (h : ∀ x ∈ l, P x) (h0 : P 0) (i : Nat) : P (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge i l.length with h1 | h1
  · rw [List.getElem?_eq_getElem h1]; exact h _ (List.getElem_mem h1)
  · rw [List.getElem?_eq_none h1]; exact h0

/-- Decide which argument of `min` and `max` it is, write indexes as sums of numbers, and use facts about all elements of a list
for the elements that occur. -/
partial def prepare (g : MVarId) (fuel : Nat := 4) : X (Option MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let mut eqs : Array Expr := #[]
  let mut idx : Std.HashSet Expr := {}
  let mut seen : Std.HashSet Expr := {}
  let mut elems : Array Expr := #[]
  let mut todo := #[ty]
  while !todo.isEmpty do
    let e := todo.back!; todo := todo.pop
    match e with
    | .app .. =>
      if seen.contains e then continue
      seen := seen.insert e
      if !e.hasLooseBVars then
        match e.getAppFnArgs with
        | (``List.length, #[_, l]) =>
          if l.isFVar then
            for d in ← getLCtx do
              if d.isImplementationDetail then continue
              let some (_, a, b) := d.type.eq? | continue
              if a.isAppOfArity ``List.length 2 && a.appArg! == l then
                let b ← instantiateMVars b
                if b.hasFVar || b.nat?.isSome then
                  if b.nat?.isSome then eqs := eqs.push (← mkExpectedTypeHint d.toExpr (← mkEq e b))
                else if let some k ← closedNat? b then eqs := eqs.push (← mkExpectedTypeHint d.toExpr (← mkEq e (mkNatLit k)))
        | (``Min.min, #[.const ``Nat _, _, a, b]) =>
          if a.nat?.isNone || b.nat?.isNone then
            if let some h := (← (omegaProve (leE a b)).run #[]).1 then eqs := eqs.push (← mkAppM ``Nat.min_eq_left #[h])
            else if let some h := (← (omegaProve (leE b a)).run #[]).1 then eqs := eqs.push (← mkAppM ``Nat.min_eq_right #[h])
        | (``Max.max, #[.const ``Nat _, _, a, b]) =>
          if a.nat?.isNone || b.nat?.isNone then
            if let some h := (← (omegaProve (leE a b)).run #[]).1 then eqs := eqs.push (← mkAppM ``Nat.max_eq_right #[h])
            else if let some h := (← (omegaProve (leE b a)).run #[]).1 then eqs := eqs.push (← mkAppM ``Nat.max_eq_left #[h])
        | (``List.getD, #[_, l, i, _]) =>
          if let some k := natLit? i then
            -- an element of an explicit list
            let mut l := l
            for _ in [0:k] do if l.isAppOfArity ``List.cons 3 then l := l.appArg!
            if l.isAppOfArity ``List.cons 3 && k < 200 then
              let x := l.appFn!.appArg!
              if l != e.getAppArgs[1]! || k == 0 then
                eqs := eqs.push (← mkExpectedTypeHint (← mkEqRefl x) (← mkEq e x)); continue
          if let (``HAppend.hAppend, #[_, _, _, _, l1, l2]) := l.getAppFnArgs then
            let h ← mkAppM ``getD_append #[l1, l2, i]
            let some (_, _, r) := (← inferType h).eq? | continue
            eqs := eqs.push (← mkExpectedTypeHint h (← mkEq e r))
          unless elems.contains e do elems := elems.push e
          if (natLit? i).isNone && !idx.contains i then
            idx := idx.insert i
            if !i.hasFVar then
              if let some k ← closedNat? i then eqs := eqs.push (← mkExpectedTypeHint (← mkEqRefl i) (← mkEq i (mkNatLit k))); continue
            let i' ← plain i
            if i' != i then
              if let some h := (← (omegaProve (← mkEq i i')).run #[]).1 then eqs := eqs.push h
        | _ => pure ()
      todo := todo ++ e.getAppArgs
    | .lam _ d b _ | .forallE _ d b _ => todo := (todo.push d).push b
    | .mdata _ b => todo := todo.push b
    | _ => pure ()
  let mut g := g
  let mut new := false
  unless eqs.isEmpty do
    let mut ts : SimpTheorems := {}
    for h in eqs do ts ← ts.add (.stx `h .missing) #[] h
    let cx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[ts]) (congrTheorems := ← getSimpCongrTheorems)
    let (g?, _) ← simpTarget g cx #[]
    let some g' := g? | return none
    new := true; g := g'
  g ← g.withContext do
    let mut g := g
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let .forallE _ t (.forallE _ m p _) _ ← instantiateMVars d.type | continue
      unless t.isAppOf ``BitVec && m.isAppOf ``Membership.mem && !p.hasLooseBVar 0 do continue
      let P := Expr.lam `x t (p.lowerLooseBVars 1 1) .default
      for e in elems do
        unless (m.find? (· == e.getAppArgs[1]!)).isSome do continue
        let some h ← observing? (m := MetaM) do
          let h0 ← decideK (mkApp P (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 0))).headBeta
          let h ← mkAppOptM ``all_getD #[some e.getAppArgs[1]!, some P, some d.toExpr, some h0, some e.getAppArgs[2]!]
          let q := (mkApp P e).headBeta
          mkExpectedTypeHint h q | continue
        let q ← inferType h
        if (← getLCtx).any fun d => d.type == q then continue
        if (← g.getDecl).lctx.any fun d => d.type == q then continue
        g := (← (← g.assert `hall q h).intro1P).2
    return g
  if new && fuel > 0 then prepare g (fuel - 1) else return some g
where
  /-- The number of a word as a sum of numbers, if it doesn't wrap. -/
  plain (i : Expr) : MetaM Expr := do
    let n2 (a b : Expr) : Expr := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
      (mkApp2 (mkConst ``instHAdd [0]) (mkConst ``Nat) (mkConst ``instAddNat)) a b
    match i.getAppFnArgs with
    | (``BitVec.toNat, #[w, e]) =>
      unless w.nat? == some 32 do return i
      let (l, s) := (parseLin e).run {}
      let p := polyOf l s.atoms.size
      let mut out : Option Expr := none
      for (a, k) in s.atoms.zip (p.extract 1 p.size) do
        if k != 1 then return i
        let x := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) a
        out := some (match out with | some o => n2 o x | none => x)
      let some o := out | return i
      if p[0]! == 0 then return o else if p[0]! < 2 ^ 31 then return n2 o (mkNatLit p[0]!) else return i
    | (``HMod.hMod, #[_, _, _, _, a, _]) => return a
    | _ => return i

/-- Lengths of lists that contracts build. -/
macro "cm_lengths" : tactic => `(tactic| try simp only [mout_length, splice_len, slice, flat_len, bytes_length, List.length_take, List.length_drop, List.length_map, List.length_range, List.length_reverse, List.length_append, List.length_cons, List.length_nil, List.length_replicate, List.length_zipWith, List.length_zip, List.length_mapIdx, List.length_zipIdx, List.length_set, List.length_modify, List.length_ofFn, List.length_dropLast])

/-- Close a goal about values. -/
partial def solveValue (g : MVarId) (depth : Nat := 0) : X Unit := do
  cmLog fun _ => return s!"{← IO.monoMsNow} value {depth} {((toString (← ppExpr (← instantiateMVars (← g.getType)))).replace "\n" " ").take 160}"
  let g ← (do let (_, g) ← g.intros; return g : MetaM MVarId)
  -- facts about several inputs at once, one fact for each
  let some g ← g.withContext (do
    if depth > 0 && (← getLCtx).any fun d => !d.isImplementationDetail && d.type.isAppOfArity ``And 2 then splitFacts g else return some g) | return
  let ty0 ← instantiateMVars (← g.getType)
  let some g ← (if ty0.isAppOf ``And || (ty0.find? fun e => e.isAppOf ``mout).isSome then pure (some g) else prepare g) | return
  g.withContext do
    let ty ← whnfR (← instantiateMVars (← g.getType))
    -- a condition that the facts decide, or that selects a list
    let usable (c : Expr) : Bool := !c.hasLooseBVars && !c.hasExprMVar && !ty.isAppOf ``And
    -- only if the first condition can't be used: one that chooses between lists. Conditions inside values stay for later
    let choosesList (_ : Unit) := (ty.find? fun t => t.isAppOfArity ``ite 5 && !t.getAppArgs[1]!.hasLooseBVars && t.getAppArgs[0]!.isAppOf ``List).map (·.getAppArgs[1]!)
    if let some c := ((findIte ty).filter usable) <|> choosesList () then
      if usable c then
        let viaFact (g : MVarId) (h : Expr) : X (Option MVarId) := g.withContext do
          -- as a rule for the condition itself: an equation `x = f x` would loop
          let hT ← instantiateMVars (← inferType h)
          let h ← if hT.isAppOf ``Eq && hT == c then mkEqTrue h else pure h
          let ts ← ({} : SimpTheorems).add (.stx `h .missing) #[] h
          let cx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[ts]) (congrTheorems := ← getSimpCongrTheorems)
          let (g?, _) ← simpTarget g cx #[(← Simp.getSimprocs)]
          return g?
        let again (g' : MVarId) : X Unit := do
          if (← instantiateMVars (← g'.getType)) == ty then throwError "not solved: {← ppGoal g'}"
          solveValue g' depth
        match (← (decideP c).run #[]).1 with
        | .yes h => if let some g ← viaFact g h then again g
                    return
        | .no h => if let some g ← viaFact g h then again g
                   return
        | .open_ =>
          if (ty.eq?.map (·.1.isAppOf ``List)).getD false && depth < 9 then
            let (s1, s2) ← g.byCases c `h
            for s in #[s1, s2] do
              if let some g ← viaFact s.mvarId (mkFVar s.fvarId) then solveValue g (depth + 1)
            return
    match ty.getAppFnArgs with
    | (``And, _) =>
      for g in ← g.constructor do solveValue g depth
      return
    | (``Eq, #[α, a, b]) =>
      if ← (do try withReducible g.refl; return true catch _ => return false : MetaM Bool) then return
      if α.isAppOf ``List then
        if (a.isAppOf ``mout || b.isAppOf ``mout) then
          let g ← if a.isAppOf ``mout then pure g else g.applySymm
          return ← solveMout g depth
        else if depth < 9 then
          let gs ← script g (← `(tactic| simp -failIfUnchanged [List.range, List.range.loop, bytes, splice, slice, -List.getD_eq_getElem?_getD, -BitVec.toNat_setWidth, -BitVec.toNat_append, cm_val, extApp, setApp, shrApp]))
          for g in gs do
            let new ← instantiateMVars (← g.getType)
            if new == ty && (a.isFVar || b.isFVar) then solveList g depth else solveValue g (depth + 1)
          return
    | _ => pure ()
    let ty ← instantiateMVars (← g.getType)
    if depth < 4 && (ty.find? fun t => t.isAppOfArity ``List.take 3 || t.isAppOf ``bytes || t.isAppOf ``List.reverse).isSome then
      let g' ← rwTake g
      let gs ← script g' (← `(tactic| simp -failIfUnchanged [bytes, le, -List.getD_eq_getElem?_getD, -BitVec.toNat_setWidth, -BitVec.toNat_append, cm_val, extApp, setApp, shrApp]))
      if let [g1] := gs then
        if (← instantiateMVars (← g1.getType)) == ty then
          -- the number of bytes is not a literal yet
          if let some gs ← splitFor g1 (.vars (← smallVars ty)) then
            for g in gs do solveValue (← clean g) (depth + 1)
            return
      for g in gs do solveValue g (depth + 1)
      return
    -- two words with the same bits, each bit an exclusive or of input bits
    if let some (_, a, b) := ty.eq? then
      if (← widthOf? a).isSome then
        if let some h ← wireEq? a b then g.assign h; return
    if ← truth g then return
    if ← wordStep g then return
    let p ← (match ty.eq? with
      | some (α, a, b) => do
        let α ← whnfR α
        if α.isAppOf ``BitVec then mkEq (← mkAppM ``BitVec.toNat #[a]) (← mkAppM ``BitVec.toNat #[b]) else pure ty
      | none => pure ty : MetaM Expr)
    let (r, _) ← (omegaProve p).run #[]
    if let some h := r then
      if p == ty then g.assign h else g.assign (← mkAppM ``BitVec.eq_of_toNat_eq #[h])
      return
    if ← bitwise g then return
    if !ty.hasFVar then
      if let some h ← observing? (m := MetaM) (decideChecked ty) then g.assign h; return
    -- a byte of a list that is built from others
    if depth < 9 && (ty.find? fun t => t.isAppOfArity ``List.getD 4 && [``List.drop, ``List.dropLast, ``List.take, ``HAppend.hAppend, ``List.map].any (t.getAppArgs[1]!.isAppOf ·)).isSome then
      let gs ← script g (← `(tactic| try simp only [getD_append, getD_take, getD_drop, getD_map, getD_dropLast, List.length_take, List.length_drop, List.length_append, List.length_map, List.length_dropLast]))
      if let [g'] := gs then
        if (← instantiateMVars (← g'.getType)) != ty then return ← byCondition g' (depth + 1)
    -- the same bytes of a list, by indices that are equal numbers
    if (ty.find? (·.isAppOfArity ``List.getD 4)).isSome then
      if let some (_, a, b) := ty.eq? then
        if let (some h, _) ← (sameIndex a b).run #[] then g.assign h; return
    cmLog fun _ => return s!"open: {← ppGoal g}"
    if depth > 0 then
      if let some h := (← refuteFacts.run #[]).1 then
        g.assign (← mkFalseElim (← g.getType) h)
        return
    -- a bitwise or of parts that depend on different inputs is 0 when each part is
    if depth < 6 then
      if let some (_, a, b) := ty.eq? then
        if let some c := wordLit? b then
          -- under shifts and masks: the field of the or that is shown
          if let some (claim, pf) ← wireField? a c then
            let m ← mkFreshExprSyntheticOpaqueMVar claim
            g.assign (← mkExpectedTypeHint (← pf m) ty)
            return ← solveValue m.mvarId! (depth + 1)
    -- a negation against a fact that denies a conjunction: assume the opposite and prove the conjunction
    if ty.isAppOfArity ``Not 1 && depth < 6 then
      if (← getLCtx).any fun d => !d.isImplementationDetail && (d.type.not?.map (·.isAppOfArity ``And 2)).getD false then
        let (_, g') ← g.intro `h
        return ← solveValue g' (depth + 1)
    if depth < 6 && (ty.find? fun t => t.isAppOfArity ``HOr.hOr 6 || t.isConstOf ``False).isSome then
      let gs ← script g (← `(tactic| try simp only [or_zero, or_zero', ext_or_zero, ext_or_zero', ext_or_one, ext_or_one', and_imp, not_and]))
      match gs with
      | [g'] =>
        if (← instantiateMVars (← g'.getType)) != ty then return ← solveValue g' (depth + 1)
        if ty.isConstOf ``False then
          for d in (← getLCtx).decls.toList.reduceOption.reverse do
            if d.isImplementationDetail then continue
            let some q := (← instantiateMVars d.type).not? | continue
            unless q.isAppOfArity ``And 2 do continue
            let m ← mkFreshExprSyntheticOpaqueMVar q
            g'.assign (mkApp d.toExpr m)
            return ← solveValue (← m.mvarId!.tryClear d.fvarId) (depth + 1)
      | _ =>
        for g in gs do solveValue g (depth + 1)
        return
    -- enumeration
    let mut xs ← smallVars ty
    if xs.isEmpty then
      -- the words that index or select in the facts
      for d in ← getLCtx do
        if d.isImplementationDetail || !(← isProp d.type) then continue
        if (d.type.find? fun t => (t.isAppOfArity ``List.getD 4 && !(t.getAppArgs[2]!.nat?).isSome) || t.isAppOfArity ``ite 5).isSome then
          for x in ← smallVars d.type do unless xs.contains x do xs := xs.push x
    let ws ← xs.mapM fun x => do return ((← whnfR (← inferType x)).getAppArgs[0]!.nat?).getD 1000
    if ws.foldl (· + ·) 0 ≤ 16 && ws.size > 0 then
      let ok ← (do
        let saved ← Meta.saveState
        try
          let ty ← instantiateMVars (← g.getType)
          let fs := (collectFVars {} ty).fvarSet
          let mut hyps := #[]
          for d in ← getLCtx do
            if d.isImplementationDetail then continue
            if ← isProp d.type then
              let s := (collectFVars {} d.type).fvarIds
              if s.size > 0 && s.all (fs.contains ·) then hyps := hyps.push d.toExpr
          let vars := xs ++ hyps
          let ty' ← mkForallFVars vars ty
          if ty'.hasFVar then throwError "facts"
          g.assign (mkAppN (← decideChecked ty') vars)
          return true
        catch _ => saved.restore; return false : MetaM Bool)
      if ok then return
    -- a truth value inside that the facts decide
    if depth < 9 then
      if let some t := ty.find? fun t => t.isAppOfArity ``Decidable.decide 2 && !t.hasLooseBVars && !t.appFn!.appArg!.hasExprMVar then
        match (← (decideP t.appFn!.appArg!).run #[]).1 with
        | .open_ => pure ()
        | .yes h | .no h =>
          let ts ← ({} : SimpTheorems).add (.stx `h .missing) #[] h
          let cx ← read
          let (g?, _) ← simpTarget g (cx.sctx.setSimpTheorems (cx.sctx.simpTheorems.push ts)) cx.procs
          let some g' := g? | return
          if (← instantiateMVars (← g'.getType)) != ty then return ← solveValue g' (depth + 1)
    -- a condition inside
    if depth < 9 then
      if let some c := findIte ty then
        if !c.hasLooseBVars then
          let (s1, s2) ← g.byCases c `h
          for s in #[s1, s2] do
            let hS ← s.mvarId.withContext do
              let h := mkFVar s.fvarId
              if (← instantiateMVars (← inferType h)).isAppOf ``Eq then mkEqTrue h else pure h
            let r ← s.mvarId.withContext do
              let ts ← ({} : SimpTheorems).add (.fvar s.fvarId) #[] hS
              let cx ← read
              let (g?, _) ← simpTarget s.mvarId (cx.sctx.setSimpTheorems (cx.sctx.simpTheorems.push ts)) cx.procs
              return g?
            if let some g := r then solveValue g (depth + 1)
          return
    if depth < 3 then
      if let some gs ← splitFor g (.vars xs) then
        for g in gs do solveValue (← clean g) (depth + 1)
        return
    if let some h := (← refuteFacts.run #[]).1 then
      g.assign (← mkFalseElim (← g.getType) h)
      return
    -- facts that contradict each other in their conditions
    if (ty.isConstOf ``False || !ty.hasFVar) && depth < 6 then
      let g' ← if ty.isConstOf ``False then pure g else g.exfalso
      if ← refuteCases g' then return
      if g' != g then throwError "not solved: {← ppGoal g'}"
    -- a fact with alternatives: each of them alone
    if ty.isConstOf ``False && depth < 6 then
      for d in (← getLCtx).decls.toList.reduceOption.reverse do
        if d.isImplementationDetail || !(← instantiateMVars d.type).isAppOfArity ``Or 2 then continue
        for a in ← g.cases d.fvarId do
          if let some g ← splitFacts a.mvarId then solveValue g (depth + 1)
        return
    -- an inequation of two words that are equal bit by bit
    if ty.isConstOf ``False then
      for d in (← getLCtx).decls.toList.reduceOption.reverse.take 4 do
        let some q := (← instantiateMVars d.type).not? | continue
        unless q.isAppOfArity ``Eq 3 do continue
        let m ← mkFreshExprSyntheticOpaqueMVar q
        if ← bitwise m.mvarId! then
          g.assign (mkApp d.toExpr m)
          return
    -- the facts may rule this case out
    if depth > 0 || (← getLCtx).any fun d => !d.isImplementationDetail && (d.type.find? fun e => e.isAppOfArity ``Or 2).isSome then
      let m ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
      if ← refuteCases m.mvarId! then g.assign (← mkFalseElim (← g.getType) m); return
    -- the last resort. A fact without variables may be false: then the path is impossible
    if (← dropClosed g).isNone then return
    -- a list that is empty by a fact has length 0, which linear arithmetic does not see
    if ← emptyLists g then return
    -- an element of a list that the contract gives by a formula over its indices
    if depth < 9 && (ty.find? fun t => t.isAppOfArity ``List.getD 4 && (t.getAppArgs[1]!.find? (·.isAppOfArity ``List.range 1)).isSome).isSome then
      let gs ← script g (← `(tactic| simp -failIfUnchanged only [getD_append, getD_map_range, getD_map_range', List.length_map, List.length_range]))
      for g' in gs do
        if (← instantiateMVars (← g'.getType)) == ty then throwError "not solved: {← ppGoal g}"
        byCondition g' (depth + 1)
      return
    if let some d := (← getLCtx).findFromUserName? `fD then
      let speaks (e : Expr) : Bool := e.containsFVar d.fvarId
      if speaks ty || (← (← getLCtx).decls.toList.reduceOption.anyM fun h => do return !h.isImplementationDetail && (← isProp h.type) && speaks (← instantiateMVars h.type)) then startOpen.set true
    throwError "not solved: {← ppGoal g}"
where
  /-- For the goal `False`: the conditions inside of facts (under `∧`, `∨`, `¬`, `if`, `decide`) that the other facts decide are evaluated, others are tried
  both ways, until a fact is false in each case. -/
  refuteCases (g : MVarId) (fuel : Nat := 4) : X Bool := g.withContext do
    let atom (e : Expr) : Bool := (e.isAppOfArity ``Eq 3 || e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``LT.lt 4) && !e.hasLooseBVars && e.hasFVar
    let mut facts : Array LocalDecl := #[]; let mut atoms : Array Expr := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isForall || t.isAppOf ``Env.Ok || t.isAppOf ``Again || !(← isProp t) then continue
      let mut here := #[]; let mut todo := #[t]; let mut n := 0
      while !todo.isEmpty && n < 200 do
        let e := todo.back!; todo := todo.pop; n := n + 1
        if let .app .. := e then
          if e.isAppOfArity ``Decidable.decide 2 || e.isAppOfArity ``ite 5 then
            let p := e.getAppArgs[if e.isAppOf ``ite then 1 else 0]!
            if atom p then here := here.push p
          else if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Not 1 then
            for p in e.getAppArgs do if atom p then here := here.push p
          todo := todo ++ e.getAppArgs
      if (t.not?.map atom).getD false then here := here.filter (· != t.appArg!)
      if here.isEmpty then continue
      facts := facts.push d
      for p in here do unless atoms.contains p || atoms.size ≥ 12 do atoms := atoms.push p
    if facts.isEmpty then return false
    let cx ← read
    let mut ts := cx.sctx.simpTheorems; let mut unknown : Option Expr := none
    for p in atoms do
      match (← (decideP p).run #[]).1 with
      | .yes h | .no h => ts := ts.push (← ({} : SimpTheorems).add (.stx `h .missing) #[] h)
      | .open_ => if unknown.isNone then unknown := some p
    for d in facts do
      let r := (← simp (← instantiateMVars d.type) (cx.sctx.setSimpTheorems ts) cx.procs).1
      if r.expr.isConstOf ``False then
        g.assign (← match r.proof? with | some p => mkEqMP p d.toExpr | none => pure (mkExpectedPropHint d.toExpr r.expr))
        return true
    let some p := unknown | return false
    if fuel == 0 then return false
    let saved ← Meta.saveState
    let (s1, s2) ← g.byCases p `h
    if ← refuteCases s1.mvarId (fuel - 1) then if ← refuteCases s2.mvarId (fuel - 1) then return true
    saved.restore
    return false
  /-- By the truth table, for goals about few input bits. -/
  truth (g : MVarId) : X Bool := g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let mut hyps := #[]
    let small ← smallBounds
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless ← isProp t do continue
      if t.isAppOf ``Env.Ok || t.isAppOf ``Again || t.isForall && !t.isArrow then continue
      hyps := hyps.push d.toExpr
    let narrow := boundOf small
    if ty.isConstOf ``False then
      -- one of the facts contradicts the others
      let xs := hyps.toList.reverse.take 6
      for x in xs do
        let t ← instantiateMVars (← inferType x)
        let some h ← truthProve (mkNot t) (hyps.filter (· != x)) narrow | continue
        let h := mkApp h x
        g.assign (← mkAuxTheorem ty h (zetaDelta := true))
        return true
      return false
    let h? ← truthProve ty hyps narrow
    let h? ← if h?.isSome then pure h? else do
      -- a few bits too many
      let xs ← smallVars ty
      let ws ← xs.mapM fun x => do return ((← whnfR (← inferType x)).getAppArgs[0]!.nat?).getD 1000
      let n := ws.foldl (· + ·) 0
      if n ≤ 20 || n > 24 then return false
      let some (x, w) := (xs.zip ws).foldl (init := none) fun (m : Option (Expr × Nat)) p => if (m.map (·.2)).getD 0 < p.2 then some p else m | return false
      let _ := w
      truthSplit ty x (n - (if n > 22 then 19 else 18))
    let some h := h? | return false
    let h ← mkAuxTheorem ty h (zetaDelta := true)
    g.assign h
    return true
  /-- A byte of a word against a digit of a number: the whole word is compared once. -/
  wordStep (g : MVarId) : X Bool := g.withContext do
    let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | return false
    let some (n, m) := (if r.isAppOfArity ``BitVec.ofNat 2 then some (r.appFn!.appArg!, r.appArg!) else none) | return false
    unless n.nat? == some 8 || n.rawNatLit? == some 8 do return false
    let (v, o, l', hl?) ← match l.getAppFnArgs with
      | (``BitVec.extractLsb', #[w, o, k, v]) =>
        let some ow := o.nat? | return false
        if w.nat? != some 32 || k.nat? != some 8 then return false
        pure (v, ow, l, none)
      | (``BitVec.setWidth, #[w, _, v]) =>
        if w.nat? != some 32 then return false
        let h := mkApp (mkConst ``byte_low) v
        pure (v, 0, ← eqRhs h, some h)
      | _ => return false
    let mut d := 1; let mut x := m; let mut ks : List Nat := []
    repeat
      let (``HDiv.hDiv, #[_, _, _, _, a, b]) := x.getAppFnArgs | break
      let some k := b.nat? | break
      d := d * k; x := a; ks := k :: ks
    if d % 2 ^ o != 0 || o + 8 > 32 then return false
    let d' := d / 2 ^ o
    let claim ← mkEq (← mkAppM ``BitVec.toNat #[v]) (← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[x, mkNatLit d'], mkNatLit 4294967296])
    let h? ← match (← get).words[claim]? with
      | some h? => pure h?
      | none =>
        let (h?, _) ← (omegaWords claim).run #[]
        modify fun s => { s with words := s.words.insert claim h? }
        pure h?
    let some h := h? | return false
    let lctx ← getLCtx
    if (← instantiateMVars h).hasAnyFVar (fun f => (lctx.find? f).isNone) then return false
    let h ← mkAppM ``byte_of_word #[mkNatLit d', mkNatLit o, ← boolEqT (mkApp2 (mkConst ``Nat.beq) (mkNatLit d) (← mkAppM ``HMul.hMul #[mkNatLit d', ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit o]])), ← litLe (o + 8) 32, h]
    -- `m = x / d`
    let natTy := mkConst ``Nat
    let divE (a : Expr) (k : Nat) : MetaM Expr := mkAppM ``HDiv.hDiv #[a, mkNatLit k]
    let mut cur := x; let mut pr := mkApp (mkConst ``div_one') x; let mut acc := 1
    for k in ks do  -- innermost first
      let f ← withLocalDeclD `y natTy fun y => do mkLambdaFVars #[y] (← divE y k)
      let h1 ← mkCongrArg f pr
      let h2 := mkApp3 (mkConst ``Nat.div_div_eq_div_mul) x (mkNatLit acc) (mkNatLit k)
      let next ← divE cur k
      pr := mkExpectedPropHint (← mkEqTrans h1 (mkExpectedPropHint h2 (← mkEq (← divE (← divE x acc) k) (← divE x (acc * k))))) (← mkEq next (← divE x (acc * k)))
      cur := next; acc := acc * k
    let f ← withLocalDeclD `y natTy fun y => do mkLambdaFVars #[y] (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) y)
    let h := mkExpectedPropHint h (← mkEq l' (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (← divE x d)))
    let h ← mkEqTrans h (← mkEqSymm (← mkCongrArg f pr))
    let h ← match hl? with | some hl => mkEqTrans hl h | none => pure h
    g.assign (mkExpectedPropHint h (← instantiateMVars (← g.getType)))
    return true
  numLit? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit? <|> wordLit? e
  /-- Equal bit by bit, for goals with bit operations only. -/
  bitwise (g : MVarId) : X Bool := g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (α, _, _) := ty.eq? | return false
    let some w := (← whnfR α).getAppArgs[0]?.bind natLit? | return false
    if !(← whnfR α).isAppOf ``BitVec || w > 64 then return false
    if (ty.find? fun t => [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``Neg.neg, ``ite, ``Mem.read].any (t.isAppOf ·) && !(t.isAppOf ``HAdd.hAdd && t.getAppArgs[0]!.isConstOf ``Nat)).isSome then return false
    let saved ← Meta.saveState
    try
      let [g] ← g.apply (mkConst ``BitVec.eq_of_getLsbD_eq) | throwError "bits"
      let (i, g) ← g.intro `i
      let (hi, g) ← g.intro `hi
      let mut g := g
      for k in [0:w] do
        let (s1, s2) ← g.withContext do g.byCases (← mkEq (mkFVar i) (mkNatLit k)) `hk
        let g1 ← subst s1.mvarId s1.fvarId
        let gs ← script g1 (← `(tactic| simp [-BitVec.getLsbD_eq_getElem, bitApp, bitLit, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight, Bool.and_comm, Bool.or_comm, Bool.xor_comm, Bool.and_left_comm, Bool.or_left_comm, Bool.xor_left_comm]))
        unless gs.isEmpty do throwError "bit {k}"
        g := s2.mvarId
      g.withContext do
        let some h := (← (omegaProve (mkConst ``False)).run #[]).1 | throwError "bits"
        let _ := hi
        g.assign (← mkFalseElim (← g.getType) h)
      return true
    catch _ => saved.restore; return false
  clean (g : MVarId) : X MVarId := do
    let c ← read
    let (g?, _) ← simpTarget g c.sctx c.procs
    match g? with
    | some g => return g
    | none => return (← mkFreshExprMVar (mkConst ``True)).mvarId!
  /-- Run a tactic script on one goal. -/
  script (g : MVarId) (t : Syntax) : MetaM (List MVarId) := do
    let (gs, _) ← Elab.runTactic g t
    return gs
  /-- Resolve `(splice l off new).getD j 0` once the new bytes are known to fit. -/
  rwSplice (g : MVarId) : X MVarId := g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some t := ty.find? fun t => t.isAppOfArity ``List.getD 4 && t.getAppArgs[1]!.isAppOfArity ``splice 3 && !t.hasLooseBVars | return g
    let #[l, off, new] := t.getAppArgs[1]!.getAppArgs | return g
    let p ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[off, ← mkAppM ``List.length #[new]], ← mkAppM ``List.length #[l]]
    let m ← mkFreshExprMVar p
    let gs ← script m.mvarId! (← `(tactic| cm_lengths))
    for g in gs do
      let (r, _) ← (omegaProve (← g.getType)).run #[]
      let some h := r | throwError "bytes do not fit {p}"
      g.assign h
    let h ← mkAppM ``getD_splice #[← instantiateMVars m, t.getAppArgs[2]!]
    let r ← g.rewrite ty h
    let g ← g.replaceTargetEq r.eNew r.eqProof
    rwSplice g
  /-- Name the bytes of `take k l` for a literal `k` that fits. -/
  rwTake (g : MVarId) : X MVarId := g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some t := ty.find? fun t => t.isAppOfArity ``List.take 3 && (natLit? t.getAppArgs[1]!).isSome && !t.hasLooseBVars && t.getAppArgs[0]!.isAppOf ``BitVec | return g
    let l := t.appArg!
    if l.isAppOf ``List.cons then return g
    let p ← mkAppM ``LE.le #[t.getAppArgs[1]!, ← mkAppM ``List.length #[l]]
    let m ← mkFreshExprMVar p
    let gs ← script m.mvarId! (← `(tactic| (try simp only [splice_len, slice, bytes_length, List.length_take, List.length_drop, List.length_reverse, List.length_append, List.length_cons, List.length_nil])))
    for g in gs do
      let (r, _) ← (omegaProve (← g.getType)).run #[]
      let some h := r | return g
      g.assign h
    let h ← mkAppM ``take_getD #[← instantiateMVars m]
    let r ← g.rewrite ty h
    let g ← g.replaceTargetEq r.eNew r.eqProof
    let gs ← script g (← `(tactic| simp only [List.range, List.range.loop, List.map_cons, List.map_nil, getD_drop, Nat.reduceAdd, Nat.add_zero]))
    match gs with
    | [g] => rwTake g
    | _ => return g
  /-- Whether the facts that a list is empty contradict the others once they are read as facts about its length. -/
  emptyLists (g : MVarId) : X Bool := g.withContext do
    let mut g' := g
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let some (α, a, b) := (← instantiateMVars d.type).eq? | continue
      unless α.isAppOfArity ``List 1 && a.isFVar && b.isAppOfArity ``List.nil 1 do continue
      let h ← mkAppM ``Iff.mpr #[← mkAppOptM ``List.length_eq_zero_iff #[none, some a], d.toExpr]
      let (_, g1) ← (← g'.assert `hlen (← inferType h) h).intro1P
      g' := g1
    if g' == g then return false
    g'.withContext do
      let some h := (← refuteFacts.run #[]).1 | return false
      g'.assign (← mkFalseElim (← g'.getType) h)
      return true
  solveMout (g : MVarId) (depth : Nat) : X Unit := do
    let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "region"
    let m := a.appArg!
    let gs ← g.apply (mkConst ``mout_eq)
    let [g1, g2] := gs | throwError "mout_eq"
    for g in ← script g1 (← `(tactic| cm_lengths)) do
      g.withContext do
        let (r, _) ← (omegaProve (← g.getType)).run #[]
        let some h := r | throwError "length {← ppGoal g}"
        g.assign h
    let (j, g2) ← g2.intro `j
    let (hj, g2) ← g2.intro `hj
    let _ := hj
    let g2 ← rwSplice g2
    -- offsets that were written
    let mut offs : Array Nat := #[]
    let mut c := m
    while c.isAppOfArity ``Mm.wr 4 do
      let #[o, s, _, c'] := c.getAppArgs | break
      let some o := natLit? o | if hasFill m then break else throwError "store at an offset that is not known"
      for k in [0:(byteAt.szOf s).getD 0] do
        unless offs.contains (o + k) do offs := offs.push (o + k)
      c := c'
    let mut gr := g2
    let mut away : Std.HashMap Nat FVarId := {}
    for o in offs do
      let (s1, s2) ← gr.withContext do gr.byCases (← mkEq (mkFVar j) (mkNatLit o)) `hoff
      let g1 ← subst s1.mvarId s1.fvarId
      let g1 ← g1.withContext do
        let some (_, a, b) := (← instantiateMVars (← g1.getType)).eq? | throwError "byte"
        let (new, h) ← absEq (m := X) (valuesOf (mkConst ``Unit) (mkConst ``Unit) (← mkListLit (mkConst ``Mm) [m])) a fun sub _ => do
          let some v ← byteAt (sub m) o | throwError "byte {o}"
          return (v, ← mkEqRefl v)
        let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq new b)
        g1.assign (← mkEqTrans h m)
        return m.mvarId!
      let g1 ← rwSplice g1
      let gs ← script g1 (← `(tactic| ((try simp only [getD_flat, flat_len]); try simp [getD_append, getD_slice, getD_take, getD_drop, getD_bytes, getD_replicate, cm_val, bytes, extApp, setApp, shrApp, List.getD_cons_zero, List.getD_cons_succ, -List.getD_eq_getElem?_getD])))
      for g in gs do solveValue g depth
      gr := s2.mvarId
      away := away.insert o s2.fvarId
    -- everywhere else
    let mut c2 := m
    while c2.isAppOfArity ``Mm.wr 4 do
      let #[o, s, v, c'] := c2.getAppArgs | break
      let some o := natLit? o | break
      let n := (byteAt.szOf s).getD 0
      let g := gr
      gr ← g.withContext do
        let p := mkNot (mkAnd (← mkAppM ``LE.le #[mkNatLit o, mkFVar j]) (← mkAppM ``LT.lt #[mkFVar j, mkNatLit (o + n)]))
        let hs := (List.range n).filterMap fun k => (away[o + k]?).map mkFVar
        let some h ← omegaProve.core hs p | throwError "offset"
        let some (_, _, b) := (← instantiateMVars (← g.getType)).eq? | throwError "byte"
        let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkApp2 (mkConst ``Mm.get) c' (mkFVar j)) b)
        g.assign (← mkNamed ``get_skip [(`o, mkNatLit o), (`j, mkFVar j), (`s, s), (`v, v), (`m, c'), (`x, b), (`h, h), (`hx, m)])
        return m.mvarId!
      c2 := c'
    gr ← rwSplice gr
    if hasFill c2 then return ← solveFilled gr depth
    let gs ← script gr (← `(tactic| ((try simp only [Mm.get]); (try simp only [List.getD_cons_zero, List.getD_cons_succ, getD_flat, getD_append, getD_slice, getD_take, getD_drop, List.length_reverse, bytes_length]); first | rfl | skip)))
    for g in gs do solveValue g depth

  /-- Lists of unknown length: the same length, and the same byte at every index. -/
  solveList (g : MVarId) (depth : Nat) : X Unit := do
    let [g1, g2] ← g.apply (mkConst ``getD_ext) | throwError "lists"
    for g in ← script g1 (← `(tactic| cm_lengths)) do
      g.withContext do
        let some h := (← (omegaProve (← g.getType)).run #[]).1 | throwError "length {← ppGoal g}"
        g.assign h
    let (_, g2) ← g2.introN 2 [`j, `hj]
    g2.withContext do
      if let some h := (← (omegaProve (mkConst ``False)).run #[]).1 then g2.assign (← mkFalseElim (← g2.getType) h)
      else solveFilled g2 depth
  /-- Byte `j` of contents that a loop has filled, for any `j`: it is in the filled part or not. -/
  solveFilled (g : MVarId) (depth : Nat) : X Unit := do
    let gs ← script g (← `(tactic| (simp only [Mm.get, fill, gen_one, Size.bytes, getD_flat, flat_len, getD_append, getD_slice, getD_take, getD_drop, getD_bytes,
      getD_replicate, getD_map, getD_dropLast, getD_cons, getD_nil, List.length_dropLast, List.length_cons, List.length_nil, List.length_replicate, List.length_map, List.length_take, List.length_drop, List.length_append]; skip)))
    cmLog fun _ => return s!"{← IO.monoMsNow} filled {gs.length}"
    for g in gs do byCondition g depth
  byCondition (g : MVarId) (depth : Nat) (fuel : Nat := 64) : X Unit := g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let c? := (ty.find? fun t => t.isAppOfArity ``ite 5 && !t.getAppArgs[1]!.hasLooseBVars).map (·.getAppArgs[1]!)
    let some c := c? | leaf g depth
    cmLog fun _ => return s!"{← IO.monoMsNow} condition {fuel} {((toString (← ppExpr c)).replace "\n" " ").take 200}"
    if fuel == 0 then throwError "not solved: {← ppGoal g}"
    let useFact (g : MVarId) (h : Expr) : X Unit := g.withContext do
      let ts ← ({} : SimpTheorems).add (.stx `h .missing) #[] h
      let cx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[ts]) (congrTheorems := ← getSimpCongrTheorems)
      let (some g, _) ← simpTarget g cx #[← Simp.getSimprocs] | return
      byCondition g depth (fuel - 1)
    let known ← (decideP c).run #[]
    if let .no h := known.1 then return ← useFact g h
    -- inside one stored value: each of its bytes alone
    if let some (j, lo, hi) := span? c then
      let mut g := g
      for k in [lo:hi] do
        let (s1, s2) ← g.withContext do g.byCases (← mkEq j (mkNatLit k)) `hoff
        let g1 ← subst s1.mvarId s1.fvarId
        let gs ← script g1 (← `(tactic| (simp [getD_append, getD_slice, getD_take, getD_drop, getD_bytes, getD_replicate, cm_val, CC2Lean.bytes, extApp, setApp, shrApp, List.getD_cons_zero, List.getD_cons_succ, -List.getD_eq_getElem?_getD])))
        for g' in gs do byCondition g' depth (fuel - 1)
        g := s2.mvarId
      -- with the facts about `j` only: a path has many others, and arithmetic would go through all their cases
      if let some h ← g.withContext do return (← (omegaAbout j.fvarId! (mkConst ``False)).run #[]).1 then
        return ← g.withContext do g.assign (← mkFalseElim (← g.getType) h)
      -- a bound says as much as the values that are ruled out, and arithmetic would try each of them on both sides
      for upper in [true, false] do
        let b := if upper then ltE j (mkNatLit lo) else leE (mkNatLit hi) j
        if let some h ← g.withContext do return (← (omegaAbout j.fvarId! b).run #[]).1 then
          let old ← g.withContext do return (← getLCtx).decls.toList.reduceOption.filter fun d => !d.isImplementationDetail && implied j lo hi upper d.type
          let mut g' := (← (← g.assert `hoff b h).intro1P).2
          for d in old.reverse do g' ← g'.tryClear d.fvarId
          return ← byCondition g' depth (fuel - 1)
      if let some h ← g.withContext do return (← (omegaProve (mkConst ``False)).run #[]).1 then
        return ← g.withContext do g.assign (← mkFalseElim (← g.getType) h)
      let some h ← g.withContext do return (← (omegaProve (mkNot c)).run #[]).1 | throwError "offsets"
      return ← useFact g (← g.withContext <| mkEqFalse h)
    match known.1 with
    | .yes h | .no h => useFact g h
    | .open_ =>
      let (s1, s2) ← g.byCases c `h
      useFact s1.mvarId (← s1.mvarId.withContext <| mkEqTrue (mkFVar s1.fvarId))
      useFact s2.mvarId (← s2.mvarId.withContext <| mkEqFalse (mkFVar s2.fvarId))
  /-- Whether `t` rules out only values of `j` that `j < lo` (`upper`) or `hi ≤ j` rules out as well. -/
  implied (j : Expr) (lo hi : Nat) (upper : Bool) (t : Expr) : Bool :=
    let range (a b : Nat) : Bool := if upper then lo ≤ a else b ≤ hi
    match t.not? with
    | some p => match p.eq? with
      | some (_, x, k) => x == j && ((natEval k).any fun k => range k (k + 1))
      | none => match span? p with
        | some (x, a, b) => x == j && range a b
        | none => false
    | none => match t.getAppFnArgs with
      | (``LT.lt, #[_, _, x, k]) => upper && x == j && ((natEval k).any (lo ≤ ·))
      | (``LE.le, #[_, _, k, x]) => !upper && x == j && ((natEval k).any (· ≤ hi))
      | _ => false
  /-- `lo ≤ j ∧ j < hi` for an unknown `j` and few values. -/
  span? (c : Expr) : Option (Expr × Nat × Nat) := do
    let (``And, #[a, b]) := c.getAppFnArgs | none
    let (``LE.le, #[_, _, lo, j]) := a.getAppFnArgs | none
    let (``LT.lt, #[_, _, j', hi]) := b.getAppFnArgs | none
    let lo ← natEval lo; let hi ← natEval hi
    guard (j.isFVar && j == j' && lo < hi && hi ≤ lo + 8)
    return (j, lo, hi)
  /-- An equation of bytes that may name the same elements by different indices. -/
  leaf (g : MVarId) (depth : Nat) : X Unit := do
    let g ← oneIndex (← clean g)
    g.withContext do
      if let some (_, a, b) := (← instantiateMVars (← g.getType)).eq? then
        if let (some h, _) ← (sameIndex a b).run #[] then g.assign h; return
      solveValue g depth
  /-- Indices that are the same number are the same term, the shortest one. -/
  oneIndex (g : MVarId) : X MVarId := g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let mut idx : Array Expr := #[]
    let mut todo := #[ty]
    while !todo.isEmpty do
      let e := todo.back!; todo := todo.pop
      if let .app .. := e then
        if e.isAppOfArity ``List.getD 4 then
          let i := e.getAppArgs[2]!
          unless i.hasLooseBVars || (natLit? i).isSome || idx.contains i do idx := idx.push i
        todo := todo ++ e.getAppArgs
    -- a number that was made a word and read again
    let mut all := idx
    for i in idx do
      if i.isAppOfArity ``BitVec.toNat 2 && i.appArg!.isAppOfArity ``BitVec.ofNat 2 then
        let n := i.appArg!.appArg!
        unless all.contains n do all := all.push n
        if let (``HSub.hSub, #[_, _, _, _, a, _]) := n.getAppFnArgs then unless all.contains a do all := all.push a
    all := all.qsort fun a b => a.approxDepth < b.approxDepth || (a.approxDepth == b.approxDepth && Expr.lt a b)
    let mut g := g
    for i in idx do
      for k in all do
        if k == i then break
        let (some h, _) ← (omegaProve (natEq i k)).run #[] | continue
        let ty ← instantiateMVars (← g.getType)
        let f := Expr.lam `x (mkConst ``Nat) (← kabstract ty i) .default
        let m ← mkFreshExprSyntheticOpaqueMVar (f.beta #[k])
        g.assign (mkApp4 (mkConst ``Eq.mpr [0]) (f.beta #[i]) (f.beta #[k]) (mkExpectedPropHint (← mkCongrArg f h) (← mkEq (f.beta #[i]) (f.beta #[k]))) m)
        g := m.mvarId!; break
    return g
  /-- Equal terms up to numbers that are equal by linear arithmetic. -/
  sameIndex (a b : Expr) : Y (Option Expr) := do
    if a == b then return some (← mkEqRefl a)
    if a.hasLooseBVars || b.hasLooseBVars || !(a.isApp || b.isApp) then return none
    if (← inferType a).isConstOf ``Nat then return ← omegaProve (natEq a b)
    unless a.isApp && b.isApp && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do return none
    let mut h ← mkEqRefl a.getAppFn
    for (x, y) in a.getAppArgs.zip b.getAppArgs do
      if x == y then h ← mkCongrFun h x
      else
        let some h' ← sameIndex x y | return none
        h ← mkCongr h h'
    return some h

/-- Close all goals about values and lists. `late`: see `Cx.late`. -/
def solveGoals (late : Bool) : TacticM Unit := do
  let gs ← getUnsolvedGoals
  for g in gs do
    g.withContext do
      let mut ok := none
      for d in ← getLCtx do
        if d.type.isAppOf ``Env.Ok then ok := some d.type.getAppArgs[1]!
      let some img := ok | throwError "no image"
      let cx ← unsafe mkCx img late
      ((solveValue g).run cx).run' {}
  setGoals []

elab "cm_solve" : tactic => solveGoals false
elab "cm_solve_late" : tactic => solveGoals true

/-- One step, for debugging. -/
elab "cm_step" : tactic => do
  let g ← getMainGoal
  let some w := wp? (noMData (← instantiateMVars (← g.getType))) | throwError "not a WP goal"
  g.withContext do
    let hE ← findOk w.E
    let cx ← unsafe mkCx (← inferType hE).getAppArgs[1]!
    let t0 ← IO.monoMsNow
    let (r, _) ← ((stepWP g w).run cx).run {}
    let t1 ← IO.monoMsNow
    IO.eprintln s!"{← ppExpr w.pc} {t1 - t0} ms"
    replaceMainGoal ((r.getD #[]).toList ++ (← getGoals).drop 1)

/-- Run a tactic so that its error is thrown. Otherwise it is logged and the goal is admitted, and a path in a thread of its own
loses the message. -/
elab "cm_strict " t:tactic : tactic => Tactic.withoutRecover (evalTactic t)

/-- How `runPaths` goes about it. -/
inductive RunMode where
  /-- unrolling first, and summaries if that fails -/
  | all
  /-- as `all`; but in the claim for any start data, once unrolling has left a contract goal open on a path that depends on that data, that is the
  end: see `startNote` -/
  | early
  /-- summaries from the start: the run that `early` has put off -/
  | summaries
  /-- the late run alone, for tests -/
  | late
  deriving BEq

/-- The end of the message of `prove_contract_early` when it has put off the run with summaries. `tools/prove` reads it. -/
def startNote : String := "start data was read as unknown bytes: the run with loop summaries is left to a later attempt"

/-- All paths of the goal. With `rounds` the run by rounds (`Rounds.lean`), and nothing else. -/
def runPaths (mode : RunMode) (rounds : Bool := false) : TacticM Unit := do
  let g ← getMainGoal
  let some w := wp? (noMData (← instantiateMVars (← g.getType))) | throwError "not a WP goal"
  g.withContext do
    let hE ← findOk w.E
    let imgE := (← inferType hE).getAppArgs[1]!
    let t0 ← IO.monoMsNow
    let long ← longContract (w.Q.getAppArgs[2]!)
    let finish (g : MVarId) : X Unit := do
     if (← get).rounds then
       let g ← nameState g .atEnd
       let (gs, _) ← Elab.runTactic g (← `(tactic| cm_strict (cm_post_rounds <;> cm_solve)))
       unless gs.isEmpty do throwError "open goals"
       return
     let gs ← (do
       -- the contract may ask for `x ^ n`, or for `n` bytes: `n` is known at the end of most paths
       let xs ← g.withContext exponents
       if xs.isEmpty then return #[g]
       return (← splitFor g (.vars xs)).getD #[g] : X (Array MVarId))
     for g in gs do
      let run (table : Bool) : X Unit := do
        let late := (← read).late
        let (gs, _) ← Elab.runTactic g (← if late && !table then `(tactic| cm_strict (cm_post_late <;> cm_solve_late)) else if table then `(tactic| cm_strict (cm_post_table <;> cm_solve)) else `(tactic| cm_strict (cm_post <;> cm_solve)))
        unless gs.isEmpty do throwError "open goals"
      -- the rules for long tables come first on a path that was already open without them, at its load, and for a contract with a long list;
      -- elsewhere they come last
      let first := (← get).longTab || long
      let saved ← Meta.saveState
      try run first catch ex =>
        cmLog fun _ => return s!"path end, table route {first}: {((← ex.toMessageData.toString).replace "\n" " ").take 400}"
        -- another run has the proof, or this one was stopped: no second attempt
        if (← (← read).failed.get).isSome then throw ex
        saved.restore
        try run (!first) catch ex' =>
          cmLog fun _ => return s!"path end, table route {!first}: {((← ex'.toMessageData.toString).replace "\n" " ").take 400}"
          -- the cause is what the old route left open: the other one often has only "no goal about a long table" to say
          throw (if first then ex' else ex)
    if rounds then
      let cx ← unsafe mkCx imgE
      -- a word that is widened stays one word
      let ts := cx.sctx.simpTheorems.map fun t => [``BitVec.setWidth_and, ``BitVec.setWidth_or, ``BitVec.setWidth_xor].foldl (fun t n => t.eraseCore (.decl n)) t
      let ts := ts.push (← ({} : SimpTheorems).addConst ``not_decide_toNat)
      discard <| ((runAll finish g).run { cx with sctx := cx.sctx.setSimpTheorems ts }).run { rounds := true }
      replaceMainGoal []
      return
    let found : IO.Ref (Option Proved) ← IO.mkRef none
    -- when a run with summaries started, for a caller that wants to know how long the same run would take for another claim
    let again ← IO.mkRef (none : Option Nat)
    let anyData := ((← getLCtx).findFromUserName? `fD).isSome
    -- first without loop summaries, then once more with them
    let runs (join : Bool) (stat : IO.Ref LoopStat) (other late : Option (IO.Ref (Option Exception) → IO.Ref (Option (Task Unit)) → MetaM Unit)) : MetaM ES := do
      let run (summ : Bool) (cx : Cx) : MetaM ES := do
        return (← ((if join then isolated g (runAll finish) else runAll finish g).run cx).run { summ }).2
      -- the end of a run that has failed. Its thread must not go on: after `otherRun` it would take a core from the paths that are resumed. After
      -- the first run nothing follows here, so there the thread is told and not waited for
      let quiet (cx : Cx) (ex : Exception) : MetaM Unit := do
        if join then stopThread cx ex else cx.failed.modify (·.or (some ex))
      let withSummaries (cellRun : IO.Ref Bool) (left : Option (IO.Ref (Option Exception) → IO.Ref (Option (Task Unit)) → MetaM Unit)) : MetaM ES := do
        unless join do again.set (some ((← IO.monoMsNow) - t0))
        let cx' := { (← unsafe mkCx imgE) with join, stat, cellRun }
        cx'.other.set left
        try run true cx' catch ex => do
          if (← found.get).isSome then stopThread cx' ex else quiet cx' ex
          throw ex
      if mode == .summaries && !join then return ← withSummaries (← IO.mkRef false) other
      let saved ← Meta.saveState
      let cx := { (← unsafe mkCx imgE) with join, stat }
      cx.other.set other
      cx.lateTry.set late
      try run false cx catch ex => do
        if (← found.get).isSome then stopThread cx ex; throw ex
        -- an unknown number of iterations, or one that this path could not count
        unless ← (anyLoop.run cx).run' {} do
          quiet cx ex
          throw ex
        stopThread cx ex
        if (← found.get).isSome then throw ex
        -- The claim for any start data, and the run has read such data. If a contract goal stayed open on a path that depends on that data, the claim most likely is
        -- false or needs the data, with summaries or without. The caller tries the claim with the start data of the image first, and this claim with summaries after that.
        if mode == .early && !join && anyData && (← startOpen.get) && !(← stat.get).tooLong then throwError "{ex.toMessageData}\n{startNote}"
        cmLog fun _ => return s!"with loop summaries, since: {← ex.toMessageData.toString}"
        saved.restore
        withSummaries cx.cellRun (← cx.other.get)
    let saved ← Meta.saveState
    let stat ← IO.mkRef {}
    let stat' ← IO.mkRef {}
    let spent ← IO.mkRef 0
    let other ← otherRun g (discard <| runs true stat' none none) found spent
    -- summaries from the start, with the rules that only this run has
    let lateStat ← IO.mkRef {}
    let lateDone ← IO.mkRef false
    let lateRun : MetaM Unit := do
      again.set (some ((← IO.monoMsNow) - t0))
      let cx := { (← unsafe mkCx imgE true) with stat := lateStat }
      try discard <| ((runAll finish g).run cx).run { summ := true } catch ex => again.set none; stopThread cx ex; throw ex
      lateDone.set true
    let lateTry ← otherRun g lateRun found spent lateSeconds "the late run"
    let st ← try (if mode == .late then do lateRun; pure ({} : ES) else runs false stat (some other) (some lateTry)) catch ex => do
      let some (h, env, tasks) ← found.get | throw ex
      saved.restore
      setEnv env
      modifyThe Core.State fun s => { s with snapshotTasks := s.snapshotTasks ++ tasks }
      g.assign h
      pure {}
    let byLate ← lateDone.get
    let byOther := (← found.get).isSome
    let ls ← (if byLate then lateStat else if byOther then stat' else stat).get
    if byLate then logInfo "proved by the late run" else if byOther then logInfo "proved by the run with joined calls"
    logInfo m!"loops: {ls.used.length} summaries, {ls.trials} trial runs, at most {ls.opens} open conditions at one branch of a path"
    if let some ms ← again.get then logInfo m!"the run with loop summaries started after {ms} ms"
    let t1 ← IO.monoMsNow
    if (← IO.getEnv "CMSTAT").isSome then
      IO.eprintln s!"steps {st.steps} splits {st.paths} omega {st.omegas} ms {t1 - t0}"
    replaceMainGoal []

elab "cm_run" : tactic => runPaths .all
elab "cm_run_early" : tactic => runPaths .early
elab "cm_run_summaries" : tactic => runPaths .summaries
elab "cm_run_late" : tactic => runPaths .late

/-- What `simp` unfolds a definition with, in steps that the proof names: for one that calls itself, copies of its equations that are not
known to hold by evaluation. Otherwise the kernel has to find the step, and it may evaluate a condition on unknown numbers instead. -/
def unfoldings (n : Name) : MetaM (Array Name) := do
  let some es ← getEqnsFor? n | return #[n]
  if es.size < 2 && !(← isRecursiveDefinition n) then return #[n]
  es.mapM fun e => do mkAuxLemma [] (← getConstInfo e).type (mkConst e)

/-- Whether a definition of these calls itself. -/
def recursive (defs : Array Name) : MetaM Bool := defs.anyM fun n => isRecursiveDefinition n

/-- Whether the run by rounds may help: the precondition of the contract uses a recursive definition, and the image has a loop. Then the bound on
the rounds of the loop may be known to the contract only, stated round by round. -/
def roundsMayHelp : TacticM Bool := do
  let g ← getMainGoal
  let some w := wp? (noMData (← instantiateMVars (← g.getType))) | return false
  g.withContext do
    let v ← getConstInfoDefn w.Q.getAppArgs[2]!.constName!
    let some pre := v.value.getAppArgs[0]!.constName? | return false
    unless ← recursive (← ownDefs pre) do return false
    let cx ← unsafe mkCx (← inferType (← findOk w.E)).getAppArgs[1]!
    (isHead 0 *> return !((← backTargets.get).getD {}).isEmpty : X Bool).run cx |>.run' {}

/-- The run by rounds (`Rounds.lean`), from the state that `cm_init` leaves. -/
def roundsRun : TacticM Unit := do
  let hpre := mkIdent `hpre; let held := mkIdent `held
  let g ← getMainGoal
  let some w := wp? (noMData (← instantiateMVars (← g.getType))) | throwError "not a WP goal"
  let c := w.Q.getAppArgs[2]!.constName!
  let v ← getConstInfoDefn c
  let mut defs := #[c]
  for x in v.value.getUsedConstants do for n in ← ownDefs x do unless defs.contains n do defs := defs.push n
  let ids := (← defs.mapM fun n => (unfoldings n : MetaM _)).flatten.map mkCIdent
  -- the simp set for contracts, without rules that open words
  let t ← `(tactic| simp [-BitVec.setWidth_ushiftRight, -BitVec.toInt_setWidth, -BitVec.toInt_srem, -BitVec.toInt_add, -BitVec.toInt_sub, -BitVec.toInt_ushiftRight, hi_append, lo_append, -BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, -BitVec.toNat_setWidth, -BitVec.toNat_append, -BitVec.toNat_and, -BitVec.toNat_or, -BitVec.toNat_xor, -BitVec.toNat_not, -BitVec.toNat_shiftLeft, -BitVec.toNat_ushiftRight, -BitVec.toNat_add, -BitVec.toNat_sub, -BitVec.toNat_neg, -BitVec.toNat_mul, -BitVec.extractLsb'_toNat, linAdd, linSub, litFirst, msbLit, extApp, setApp, shrApp, -List.getD_eq_getElem?_getD, -List.headD_eq_head?_getD, List.getD_cons_zero, List.getD_cons_succ, $[$ids:ident],*, cm_val, cm_post, CC2Lean.slice, CC2Lean.le, toNat_pair'])
  let sim ← IO.mkRef none
  let m ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
  discard <| Tactic.run m.mvarId! do
    let c ← mkSimpContext t (eraseLocal := false)
    sim.set (some (c.ctx, c.simprocs))
  roundSet.set (← sim.get)
  roundRecs.set (← defs.filterM fun n => (isRecursiveDefinition n : MetaM _))
  evalTactic (← `(tactic| have $held := Held.mk $hpre))
  let recs ← roundRecs.get
  preFacts recs
  let g ← getMainGoal
  let g ← g.withContext do
    let mut g := g
    -- what is known about the input beside the premise: not the parts of it that go through rounds
    for d in (← getLCtx).decls.toList.reduceOption.reverse do
      if d.isImplementationDetail || !(← isProp d.type) then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOf ``Env.Ok then continue
      if ty.isAppOfArity ``Held 1 then
        let (h, g') ← (← g.withContext do
          let (T, e) ← openContract ty.appArg! (← roundRecs.get)
          g.assert `__held T (← mkEqMP e d.toExpr)).intro1P
        hide g' h
        g ← g'.tryClear d.fvarId
      else if (ty.find? fun e => e.isConst && recs.contains e.constName!).isSome then g ← g.tryClear d.fvarId
    return g
  replaceMainGoal [g]
  runPaths .all true

elab "cm_run_rounds" : tactic => roundsRun

/-- The proof after `cm_init`. For a function that the run by rounds may help, a caller can set a limit (`cm.limit`): at the limit, or when the proof
fails, the process ends, and `tools/prove` starts the run by rounds in a new one. The messages then hold `roundsNote`. For every other function the option
does nothing. Summaries and the late run are not that attempt. -/
def cmGo (mode : RunMode) : TacticM Unit := do
  let old : TacticM Unit := do
    evalTactic (← `(tactic| cm_pre))
    runPaths mode
  let secs := cm.limit.get (← getOptions)
  unless secs > 0 && mode != .summaries && mode != .late && (← roundsMayHelp) do return ← old
  let over ← endAfter secs
  try old catch ex =>
    over.set true
    -- the process ends here as well: threads of this proof may be at work for minutes
    endNow s!"error: {← ex.toMessageData.toString}\n{roundsNote}: this proof has failed"
  over.set true

elab "cm_go" : tactic => cmGo .all
elab "cm_go_early" : tactic => cmGo .early
elab "cm_go_summaries" : tactic => cmGo .summaries

/-- Proof of `MeetsContract image signature contract`, or of `MeetsContractAnyData ..`, without any input of its own. -/
macro "prove_contract" : tactic => `(tactic| (cm_shape; cm_init; cm_go))
/-- `prove_contract` for a caller that tries the claim with the start data of the image next: for `MeetsContractAnyData`, when unrolling
has left a contract goal open on a path that depends on start data, the run with loop summaries does not follow, and the message ends with `startNote`. If a loop is too long to unroll, the
summaries follow at once. Where rounds may help, `cm.limit` ends this attempt the same way as `prove_contract`. -/
macro "prove_contract_early" : tactic => `(tactic| (cm_shape; cm_init; cm_go_early))
/-- `prove_contract` with loop summaries from the start: the run that `prove_contract_early` has put off. -/
macro "prove_contract_summaries" : tactic => `(tactic| (cm_shape; cm_init; cm_go_summaries))
/-- The late run of `prove_contract` alone (docs/proofs.md, step 14), for tests: `tools/prove` never uses it. -/
macro "prove_contract_late" : tactic => `(tactic| (cm_shape; cm_init; cm_pre; cm_run_late))
/-- `prove_contract` by rounds (`Rounds.lean`) and nothing else. `tools/prove` tries it where `cm_go` says that it is next. -/
macro "prove_contract_rounds" : tactic => `(tactic| (cm_shape; cm_init; cm_run_rounds))

end CortexM.Prove
