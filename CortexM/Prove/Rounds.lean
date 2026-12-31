import CortexM.Prove.LoopCell
import CortexM.Prove.RoundWords
import CortexM.Prove.RoundWords
/-! The run by rounds, for a loop that repeats a computation on its own results until a test on the data lets it go.

Unrolled, a round holds the terms of all rounds before it, so every question to the arithmetic gets longer, and the contract, which says the
same in its own words, can't be compared at that depth. This run does three things about it.
1. At the head of a loop, and before the test that ends a round, each computed value gets a name: a new word that is equal to it (`nameState`). The equation is kept out of sight of
   the other tactics. What the round computes is then written with the names of the round before.
2. The words of the contract are replaced by names and pairs of names, one round at a time, from the inside (`matchWords`).
3. The premises of the contract are brought forward the same way at each head, and what the tests of the path decide is dropped (`advance`). When a
   premise says that one of the next `n` rounds is the last, nothing is left of it after `n` failed tests, and the path is closed. -/
namespace CortexM.Prove
open Lean Meta Elab Tactic CortexM.Machine

/-- Targets of jumps back, read off the code, for the image of this proof. -/
initialize backTargets : IO.Ref (Option (Std.HashSet Nat)) ← IO.mkRef none

/-- Whether the instruction at `a` jumps back under a condition. -/
def testsBack (a : Nat) : X Bool := do
  let some (.b c d, _) ← peek a | return false
  return !(c matches .al) && (a + 4 + d.toNat) % 2 ^ 32 ≤ a

def isHead (a : Nat) : X Bool := do
  let hs ← match ← backTargets.get with
    | some hs => pure hs
    | none =>
      let mut hs : Std.HashSet Nat := {}
      for c in (← read).image.code do
        let mut a := c.base.toNat
        while a < c.base.toNat + c.size do
          match ← peek a with
          | some (.b _ d, len) =>
            let h := (a + 4 + d.toNat) % 2 ^ 32
            if h ≤ a then hs := hs.insert h
            a := a + len
          | some (_, len) => a := a + max len 2
          | none => a := a + 2
      backTargets.set (some hs)
      pure hs
  return hs.contains a

/-- The names on this path, oldest first: the word, what it is equal to, and the equation. -/
def names : MetaM (Array (Expr × Expr × FVarId)) := do
  let mut out := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail && d.userName.eraseMacroScopes == `__name do continue
    let some (_, x, v) := (← instantiateMVars d.type).eq? | continue
    out := out.push (x, v, d.fvarId)
  return out

/-- Keep a hypothesis out of sight of the tactics. -/
def hide (g : MVarId) (h : FVarId) : MetaM Unit :=
  modifyMCtx fun m => m.modifyExprMVarDecl g fun d => { d with lctx := d.lctx.setKind h .implDetail }

def visibleFacts : MetaM (Array LocalDecl) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOf ``Env.Ok || t.isAppOf ``Again || t.isForall && !t.isArrow then continue
    if ← isProp t then out := out.push d
  return out

/-- Give the smallest computed value of the state a name, then the next, until none is left. -/
partial def nameState (g : MVarId) (atEnd : Bool) (fuel : Nat := 64) : X MVarId := do
  let next? ← g.withContext do
    let some w := wp? (← instantiateMVars (← g.getType)).consumeMData | return none
    -- addresses are not computed values
    let mut bases : Std.HashSet FVarId := {}
    for s in listElems w.G do for x in (collectFVars {} (s.getAppArgs[2]!)).fvarIds do bases := bases.insert x
    let known := (← names).foldl (fun (s : Std.HashSet FVarId) (x, _) => s.insert x.fvarId!) {}
    let computed (v : Expr) : Bool :=
      let n := Rounds.ops v
      (n ≥ 2 || !atEnd && n ≥ 1 && (v.find? fun e => e.isFVar && known.contains e.fvarId!).isSome) &&
        (v.find? fun e => e.isFVar && bases.contains e.fvarId!).isNone
    let mut out : Array Expr := #[]
    for v in valuesOf w.r (mkConst ``Unit) w.C do
      unless (← widthOf? v) == some 32 do continue
      if (v.find? fun e => e.isAppOf ``Mem.read).isSome then
        -- a value from a table: its index
        for t in Rounds.subterms v fun t => t.isAppOfArity ``Mem.read 3 && !t.appArg!.hasLooseBVars do
          if let (``HAdd.hAdd, #[_, _, _, _, i, _]) := t.appArg!.getAppFnArgs then if computed i then out := out.push i
      -- a word of the input that the loop starts from
      else if computed v || !atEnd && v.isAppOfArity ``HAppend.hAppend 6 then out := out.push v
    return out.foldl (init := none) fun (m : Option Expr) v => match m with
      | some u => if v.approxDepth < u.approxDepth then some v else m
      | none => some v
  let some v := next? | return g
  if fuel == 0 then return g
  -- the facts that speak of the value get the name, too
  let facts ← g.withContext do
    return (← visibleFacts).filterMap fun d => if (d.type.find? (· == v)).isSome then some d.fvarId else none
  let ns ← g.withContext do facts.mapM (·.getUserName)
  let (_, g) ← g.revert facts (preserveOrder := true)
  let g ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let ty := ty.replace fun e => if e == v then some (.bvar 0) else none
    let P := Expr.lam `x wordTy ty .default
    let all ← withLocalDeclD `n wordTy fun x => do withLocalDeclD `__name (← mkEq x v) fun h => do
      mkForallFVars #[x, h] (P.beta #[x])
    let m ← mkFreshExprSyntheticOpaqueMVar all
    g.assign (mkApp4 (mkConst ``name_it) wordTy v P m)
    return m.mvarId!
  let (x, g) ← g.intro1P
  let (h, g) ← g.intro1P
  hide g h
  let (_, g) ← g.introN facts.size ns.toList
  cmLog fun _ => g.withContext do return s!"named {← ppExpr (mkFVar x)}"
  nameState g atEnd (fuel - 1)

/-- Statements about one round that are proved so far, or could not be proved. Leaves share them. -/
initialize provedRounds : IO.Ref (Std.HashMap Expr (Option Name)) ← IO.mkRef {}

/-- XOR, AND or OR of two numbers in halves, whole or its low half, against words of the run. -/
def byHalves (t m : Expr) : MetaM (Option Expr) := do
  let half? (e : Expr) : Option (Expr × Expr) := do
    guard (e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 5).isAppOfArity ``HMul.hMul 6 && ((e.getArg! 5).getArg! 4).nat? == some 4294967296)
    let a := e.getArg! 4; let b := (e.getArg! 5).getArg! 5
    guard (a.isAppOfArity ``BitVec.toNat 2 && b.isAppOfArity ``BitVec.toNat 2)
    return (a.appArg!, b.appArg!)
  let low := t.isAppOfArity ``HMod.hMod 6 && (t.getArg! 5).nat? == some 4294967296
  let u := if low then t.getArg! 4 else t
  let some (n, comm) := (match u.getAppFn.constName? with
    | some ``HXor.hXor => some (if low then ``low_xor else ``both_xor, ``Nat.xor_comm)
    | some ``HAnd.hAnd => some (if low then ``low_and else ``both_and, ``Nat.and_comm)
    | some ``HOr.hOr => some (if low then ``low_or else ``both_or, ``Nat.or_comm)
    | _ => none) | return none
  unless u.getAppNumArgs == 6 do return none
  let x := u.getArg! 4; let y := u.getArg! 5
  let (some (a, b), some (c, d)) := (half? x, half? y) | return none
  let want ← mkEq t m
  let h := mkAppN (mkConst n) #[a, b, c, d]
  if (← inferType h).eq?.any (·.2.2 == m) then return some (mkExpectedPropHint h want)
  let h := mkAppN (mkConst n) #[c, d, a, b]
  if (← inferType h).eq?.any (·.2.2 == m) then
    let flip := mkApp2 (mkConst comm) x y
    let flip ← if low then mkCongrArg (← withLocalDeclD `z (mkConst ``Nat) fun z => do mkLambdaFVars #[z] (← mkAppM ``HMod.hMod #[z, mkNatLit 4294967296])) flip else pure flip
    return some (mkExpectedPropHint (← mkEqTrans flip h) want)
  return none

/-- A proof of `t = m` as a closed statement of its own: the names in `t` are plain words in it, others stand for what they are equal to.
The two halves of a pair are proved one by one if they are not proved together. -/
def proveMatch (prove : Expr → Y (Option Expr)) (ns : Array (Expr × Expr × FVarId)) (t m : Expr) : X (Option Expr) := do
  let mut m' := m
  let mut pf ← mkEqRefl m   -- m' = m
  for (x, v, h) in ns.reverse do
    unless m'.containsFVar x.fvarId! && !t.containsFVar x.fvarId! do continue
    let f ← mkLambdaFVars #[x] m'
    pf ← mkEqTrans (← mkCongrArg f (← mkEqSymm (mkFVar h))) pf
    m' := m'.replaceFVar x v
    pf := mkExpectedPropHint pf (← mkEq m' m)
  let goal ← mkEq t m'
  let lctx ← getLCtx
  let xs := ((collectFVars {} goal).fvarIds.map mkFVar).qsort fun a b => (lctx.get! a.fvarId!).index < (lctx.get! b.fvarId!).index
  let stmt ← instantiateMVars (← mkForallFVars xs goal)
  if stmt.hasFVar || stmt.hasMVar then return none
  let done (n : Name) : MetaM (Option Expr) := return some (← mkEqTrans (mkExpectedPropHint (mkAppN (mkConst n) xs) goal) pf)
  match (← provedRounds.get)[stmt]? with
  | some none => return none
  | some (some n) => if (← getEnv).contains n then return ← done n
  | none => pure ()
  let t0 ← IO.monoMsNow
  let find : X (Option Expr) := do
    if let some h ← byHalves t m' then return some h
    -- the bytes of the input as numbers
    let (t', ht) ← if (t.find? fun e => e.isAppOf ``CC2Lean.le).isSome then do
        let ts ← ({} : SimpTheorems).addDeclToUnfold ``CC2Lean.le
        let ts ← ts.addConst ``Nat.mul_zero
        let ts ← ts.addConst ``Nat.add_zero
        let r := (← simp t (← Simp.mkContext (simpTheorems := #[ts])) #[]).1
        pure (r.expr, ← r.getProof)
      else pure (t, ← mkEqRefl t)
    let ask (p : Expr) : X (Option Expr) := do return (← (prove p).run #[]).1
    -- a word that is put together from the ends of two others is a sum
    let (m0, hm) ← if (m'.find? fun e => e.isAppOf ``HOr.hOr).isSome then do
        let ts ← ({} : SimpTheorems).addConst ``funnel
        let ts ← ts.addConst ``funnel'
        let r := (← simp m' (← Simp.mkContext (simpTheorems := #[ts]) (congrTheorems := ← getSimpCongrTheorems)) #[← Simp.getSimprocs]).1
        pure (r.expr, ← mkEqSymm (← r.getProof))
      else pure (m', ← mkEqRefl m')
    let m1 := m'; let m' := m0
    let back (h : Expr) : MetaM Expr := do mkEqTrans (← mkEqTrans ht h) (mkExpectedPropHint hm (← mkEq m' m1))
    if let some h ← ask (← mkEq t' m') then return some (← back h)
    unless m'.isAppOfArity ``HAdd.hAdd 6 do return none
    let k := mkNatLit 4294967296
    let some h1 ← ask (← mkEq (← mkAppM ``HMod.hMod #[t', k]) (m'.getArg! 4)) | return none
    let some h2 ← ask (← mkEq (← mkAppM ``HDiv.hDiv #[t', k]) ((m'.getArg! 5).getArg! 5)) | return none
    return some (← back (mkExpectedPropHint (← mkAppM ``of_halves #[h1, h2]) (← mkEq t' m')))
  -- without the facts of the path: only the words themselves
  let only := xs.foldl (fun (l : LocalContext) x => l.addDecl (lctx.get! x.fvarId!)) {}
  let h? ← withLCtx only {} do
    let some h ← (try find catch _ => pure none) | return none
    let h ← mkLambdaFVars xs (← instantiateMVars h)
    if h.hasFVar || h.hasMVar then return none
    return some (← auxThm "a round" stmt h)
  let t1 ← IO.monoMsNow
  cmLog fun _ => do
    if h?.isSome then return s!"round: proved in {t1 - t0} ms"
    return s!"round: OPEN in {t1 - t0} ms: {← ppExpr goal}"
  let n? := h?.bind (·.getAppFn.constName?)
  provedRounds.modify (·.insert stmt n?)
  let some n := n? | return none
  done n

/-- The number with these halves. -/
def pairE (x y : Expr) : Expr := natAdd (wordNat x) (natMul 4294967296 (wordNat y))

/-- `T` with the words of the contract replaced by names and words of the run, and the proof of the equation. The term of the contract and
the word are matched by their values on made-up inputs, and each match is proved. -/
def matchWords (prove : Expr → Y (Option Expr)) (T : Expr) : X (Expr × Option Expr) := do
  let ns ← names
  let mut cache : Std.HashMap Expr (Option (Array Nat)) := {}
  for (x, v, _) in ns do
    let (r, c) ← (Rounds.value v).run cache
    cache := c.insert x r
  let isWord (e : Expr) : Bool := e.hasFVar && (match e.getAppFn.constName? with
    | some c => [``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HXor.hXor, ``HAnd.hAnd, ``HOr.hOr, ``HAppend.hAppend, ``HShiftRight.hShiftRight, ``HShiftLeft.hShiftLeft, ``BitVec.setWidth,
        ``BitVec.extractLsb'].contains c
    | none => false)
  -- the words that the contract may speak of: names, the newest first, then words of the facts and of `T`, the largest first
  let mut words : Array Expr := (ns.map (·.1)).reverse
  let mut from_ : Array Expr := #[T]
  for d in ← visibleFacts do from_ := from_.push (← instantiateMVars d.type)
  for e in from_ do
    for t in (Rounds.subterms e isWord).reverse do
      if (← (do try widthOf? t catch _ => return none : MetaM (Option Nat))) == some 32 then unless words.contains t do words := words.push t
    -- the halves of numbers of eight bytes
    for t in Rounds.subterms e fun t => t.isAppOfArity ``CC2Lean.le 1 do
      let bs := listElems t.appArg!
      if bs.size % 4 == 0 then
        for i in [0:bs.size / 4] do
          let w := bvAppend 24 8 (bvAppend 16 8 (bvAppend 8 8 bs[4 * i + 3]! bs[4 * i + 2]!) bs[4 * i + 1]!) bs[4 * i]!
          unless words.contains w do words := words.push w
  let mut table : Std.HashMap (Array Nat) (Array Expr) := {}
  for x in words do
    let (r, c) ← (Rounds.value x).run cache
    cache := c
    let some vs := r | continue
    let old := table.getD vs #[]
    if old.size < 3 then table := table.insert vs (old.push x)
  let mut T := T
  cmLog fun _ => return s!"dbg {ns.size} names, {words.size} words, {table.size} with values, {(Rounds.subterms T Rounds.isNumber).size} numbers, not understood {(← Rounds.notUnderstood.get).toList}"
  let mut pf : Option Expr := none
  let mut failed : Std.HashSet Expr := {}
  for _ in [0:400] do
    let mut found : Option (Expr × Array Expr) := none
    let terms := Rounds.subterms T Rounds.isNumber
    -- a number that the contract cuts is matched as it is cut
    let cut := terms.foldl (init := ({} : Std.HashMap Expr Expr)) fun s t => if t.isAppOfArity ``HMod.hMod 6 then s.insert (t.getArg! 4) t else s
    for t in terms do
      if failed.contains t then continue
      let (r, c) ← (Rounds.value t).run cache
      cache := c
      let some vs := r | continue
      -- a small number could be equal to another by chance
      unless vs.all (· ≥ 65536) do continue
      if let some u := cut[t]? then
        let (r', c) ← (Rounds.value u).run cache
        cache := c
        if r' == some vs then continue
      let low := vs.map (· % 4294967296); let high := vs.map (· / 4294967296)
      let some xs := table[low]? | continue
      if high.all (· == 0) then
        found := some (t, xs.map wordNat); break
      let some ys := table[high]? | continue
      let ms := (ys.flatMap fun y => xs.map fun x => pairE x y).extract 0 4
      if ms.contains t then continue
      found := some (t, ms); break
    let some (t, ms) := found | break
    let mut new := none
    for m in ms do
      if let some h ← proveMatch prove ns t m then new := some (m, h); break
    match new with
    | none =>
      failed := failed.insert t
      -- a few wrong guesses are cheap, many mean that this is no computation of this kind
      if failed.size > 8 then break
    | some (m, h) =>
      let f ← withLocalDeclD `y (mkConst ``Nat) fun y => mkLambdaFVars #[y] (T.replace fun e => if e == t then some y else none)
      let T' := (f.beta #[m])
      let h := mkExpectedPropHint (← mkCongrArg f h) (← mkEq T T')
      pf := some (← match pf with | none => pure h | some p => mkEqTrans p h)
      T := T'
  return (T, pf)

/-- Bring the premises of the contract forward to this round: write them with the names, and drop the parts that the tests of the path decide.
`none` if nothing is left of one, so that the path is closed. Before the test of this round (`tested` is false) they are only written with names. -/
def advance (prove : Expr → Y (Option Expr)) (g : MVarId) (tested : Bool) : X (Option MVarId) := do
  let held ← g.withContext do
    return (← getLCtx).decls.toList.reduceOption.toArray.filterMap fun d => if d.isImplementationDetail && d.userName.eraseMacroScopes == `__held then some d.fvarId else none
  let mut g := g
  for h in held do
    let r ← g.withContext do
      let T0 ← instantiateMVars (← h.getType)
      let (T, pf?) ← matchWords prove T0
      let mut T := T
      let mut p := match pf? with | some e => mkApp4 (mkConst ``Eq.mp [0]) T0 T e (mkFVar h) | none => mkFVar h
      while tested do
        if let (``Or, #[a, b]) := T.getAppFnArgs then
          match ← ask a with
          | .no k => p := mkApp4 (mkConst ``or_left_no) a b p k; T := b; continue
          | _ => break
        break
      if tested then
        if let .no k ← ask T then return some (none, ← mkEqMP k p)
      return if T == T0 then none else some (some T, p)
    if let some (_, p) := r then g.withContext do
      let t0 ← IO.monoMsNow
      let r := Kernel.check (← getEnv) (← getLCtx) (← instantiateMVars p)
      let ok := match r with | .ok _ => "ok" | .error _ => "bad"
      cmLog fun _ => return s!"dbg advance {ok} {(← IO.monoMsNow) - t0} ms"
    match r with
    | none => pure ()
    | some (none, p) =>
      g.withContext do g.assign (← mkFalseElim (← g.getType) p)
      cmLog fun _ => return "a premise excludes another round"
      return none
    | some (some T, p) =>
      let (h', g') ← (← g.withContext (g.assert `__held T p)).intro1P
      hide g' h'
      g ← g'.tryClear h
  return some g
where
  /-- A condition that the facts did not decide is not asked again: later rounds say nothing about it. -/
  ask (a : Expr) : X Decision := do
    if (← get).stuck.contains a || a.isAppOfArity ``Or 2 then return .open_
    let t0 ← IO.monoMsNow
    let r ← (← (decideP a).run #[]).1 |> pure
    cmLog fun _ => return s!"premise: {match r with | .yes _ => "yes" | .no _ => "no" | .open_ => "open"} in {(← IO.monoMsNow) - t0} ms"
    if r matches .open_ then modify fun s => { s with stuck := s.stuck.insert a }
    return r

/-- `take`, `drop` and `slice` of a list with explicit elements, evaluated. The result is equal by evaluation. -/
partial def listsEvaluated (e : Expr) : Expr := e.replace fun t => do
  guard (t.isAppOfArity ``List.take 3 || t.isAppOfArity ``List.drop 3 || t.isAppOfArity ``CC2Lean.slice 3)
  let some r := list? t | none
  return r
where
  list? (e : Expr) : Option Expr := do
    if e.isAppOf ``List.cons || e.isAppOf ``List.nil then return e
    let cut (l : Expr) (from_ n : Nat) : Option Expr := do
      let mut l := l
      for _ in [0:from_] do if l.isAppOfArity ``List.cons 3 then l := l.appArg!
      let mut xs := #[]
      for _ in [0:n] do
        if l.isAppOfArity ``List.cons 3 then
          xs := xs.push l.appFn!; l := l.appArg!
      let ty ← l.getAppArgs[0]?
      if n < 100000 then
        guard (l.isAppOf ``List.cons || l.isAppOf ``List.nil)
        return xs.foldr (fun f l => mkApp f l) (mkApp (mkConst ``List.nil [0]) ty)
      else return l
    if e.isAppOfArity ``List.take 3 then cut (← list? e.appArg!) 0 (← natLit? (e.getArg! 1))
    else if e.isAppOfArity ``List.drop 3 then
      let mut l ← list? e.appArg!
      for _ in [0:← natLit? (e.getArg! 1)] do if l.isAppOfArity ``List.cons 3 then l := l.appArg!
      return l
    else if e.isAppOfArity ``CC2Lean.slice 3 then cut (← list? (e.getArg! 0)) (← natLit? (e.getArg! 1)) (← natLit? (e.getArg! 2))
    else none

/-- Before the run by rounds: premises with alternatives are kept out of sight. They are long, and `advance` reads them. -/
def holdPremises (g : MVarId) : MetaM MVarId := do
  let hs ← g.withContext do
    return (← visibleFacts).filterMap fun d =>
      if (d.type.find? fun e => e.isAppOfArity ``Or 2 || e.isAppOfArity ``ite 5).isSome && (Rounds.subterms d.type Rounds.isNumber).size ≥ 4 then some d.fvarId else none
  let mut g := g
  for h in hs do
    let (h', g') ← (← g.withContext do g.assert `__held (listsEvaluated (← instantiateMVars (← h.getType))) (mkFVar h)).intro1P
    hide g' h'
    g ← g'.tryClear h
  return g

end CortexM.Prove
