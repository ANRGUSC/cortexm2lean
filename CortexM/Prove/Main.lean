import CortexM.Prove.Drive
import CortexM.Prove.Lists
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

/-- Context of the executor. -/
unsafe def mkCx (imgE : Expr) : MetaM Cx := do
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
  for n in #[``linAdd, ``linSub, ``linNeg] do own ← own.add n true
  return { image, imgE, sctx, procs := #[procs, own] }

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

/-- Unfold the precondition into facts. -/
elab "cm_pre" : tactic => do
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
  let defs ← ownDefs pre
  let ids := (#[c] ++ defs).map fun n => mkIdent n
  evalTactic (← `(tactic| (try simp [-BitVec.toNat_setWidth, -BitVec.toNat_append, $[$ids:ident],*, cm_val, cm_post, slice, le] at $hpre:ident)))
  if !(← getGoals).isEmpty then
    evalTactic (← `(tactic| cm_facts))
    if !(← getGoals).isEmpty then
      listVars
      evalTactic (← `(tactic| try simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at *))
      evalTactic (← `(tactic| cm_facts))

/-- Use a new fact: substitute a variable, or rewrite the state with it. `none` if it settles the goal. -/
def absorb (g : MVarId) (h : FVarId) : X (Option MVarId) := g.withContext do
  let P ← instantiateMVars (← h.getType)
  if let some (_, a, b) := P.eq? then
    if (a.isFVar && !b.containsFVar a.fvarId!) || (b.isFVar && !a.containsFVar b.fvarId!) then
      if let some g ← (observing? (m := MetaM) (subst g h) : MetaM _) then return ← renorm g none
  renorm g (some h)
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

/-- Split a goal as the failed step asks. Empty array: no split possible. -/
def splitFor (g : MVarId) (wt : Want) : X (Option (Array MVarId)) := g.withContext do
  match wt with
  | .cond p =>
    let (s1, s2) ← g.byCases p `h
    let a ← absorb s1.mvarId s1.fvarId
    let b ← absorb s2.mvarId s2.fvarId
    return some (a.toArray ++ b.toArray)
  | .vars xs =>
    for x in xs do
      for n in [2, 4, 8, 16, 24, 40, 72] do
        let nat ← mkAppM ``BitVec.toNat #[x]
        let (ok, _) ← (omegaProve (← mkAppM ``LT.lt #[nat, mkNatLit n])).run #[]
        if ok.isSome then
          let some w := (← whnfR (← inferType x)).getAppArgs[0]? | continue
          let mut out := #[]
          let mut g := g
          for k in [0:n] do
            let lit := mkApp2 (mkConst ``BitVec.ofNat) w (mkNatLit k)
            let p ← mkEq x lit
            let (d, _) ← g.withContext ((decideP p).run #[])
            match d with
            | .no _ => continue
            | _ => pure ()
            let (s1, s2) ← g.byCases p `h
            if let some a ← absorb s1.mvarId s1.fvarId then out := out.push a
            g := s2.mvarId
          -- the rest is impossible
          g.withContext do
            let (h, _) ← (omegaProve (mkConst ``False)).run #[]
            let some h := h | throwError "enumeration of {x} is not complete"
            g.assign (← mkFalseElim (← g.getType) h)
          return some out
    return none

/-- Run all paths. Goals at the return address are given back. -/
def runAll (g : MVarId) : X (Array MVarId) := do
  let mut todo := #[g]
  let mut out := #[]
  while !todo.isEmpty do
    let g := todo.back!; todo := todo.pop
    if (← get).steps > (← read).maxSteps then throwError "step limit"
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    match wp? ty with
    | none => out := out.push g
    | some w =>
      let saved ← Meta.saveState
      modify fun s => { s with want := none, fresh := #[] }
      let res : Except MessageData (Option (Array MVarId)) ← (try return .ok (← stepWP g w) catch ex => return .error ex.toMessageData)
      match res with
      | .ok none => out := out.push g
      | .ok (some new) =>
        let fresh := (← get).fresh
        let mut new' := #[]
        for g in new do
          match fresh.find? (·.1 == g) with
          | none => new' := new'.push g
          | some (_, h) => if let some g ← absorb g h then new' := new'.push g
        todo := todo ++ new'.reverse
      | .error msg =>
        let st ← get
        saved.restore
        set { st with want := none }
        let new? ← match st.want with
          | none => pure none
          | some wt => splitFor g wt
        match new? with
        | some new => todo := todo ++ new.reverse
        | none => throwError "at {w.pc}: {msg}\n{← ppGoal g}"
  return out

elab "cm_run" : tactic => do
  let g ← getMainGoal
  let some w := wp? (noMData (← instantiateMVars (← g.getType))) | throwError "not a WP goal"
  g.withContext do
    let hE ← findOk w.E
    let imgE := (← inferType hE).getAppArgs[1]!
    let cx ← unsafe mkCx imgE
    let t0 ← IO.monoMsNow
    let (gs, st) ← ((runAll g).run cx).run {}
    let t1 ← IO.monoMsNow
    trace[Meta.debug] "steps {st.steps} splits {st.paths} omega {st.omegas} ends {gs.size} ms {t1 - t0}"
    logInfo m!"steps {st.steps} splits {st.paths} omega {st.omegas} ends {gs.size} ms {t1 - t0}"
    replaceMainGoal gs.toList

/-- Case split on the shape of the input, given by the parameters. -/
elab "cm_shape" : tactic => do
  let g ← getMainGoal
  let_expr MeetsContract _ sig _ := ← instantiateMVars (← g.getType) | throwError "not a MeetsContract goal"
  let s ← unsafe evalE (List Param) (mkApp (mkConst ``List [0]) (mkConst ``Param)) (mkApp (mkConst ``Signature.params) sig)
  evalTactic (← `(tactic| refine meets_of (by decide) ?_))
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
  evalTactic (← `(tactic| simp only [$ce:ident, $cd:ident, segs, conts, putArgs, place, $(mkIdent sigE.constName!):ident, extend, List.map_nil,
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

end CortexM.Prove
