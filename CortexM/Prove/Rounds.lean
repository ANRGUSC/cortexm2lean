import CortexM.Prove.LoopCell
import CortexM.Prove.RoundWords
/-! The run by rounds, for a loop that repeats a computation on its own results until a test on the data lets it go.

Unrolled, a round holds the terms of all rounds before it, so every question to the arithmetic gets longer, and the contract, which says the
same in its own words, can't be compared at that depth. This run does three things about it.
1. At the head of a loop, and before each branch, each computed value gets a name: a new word that is equal to it (`nameState`). The equation is kept out of sight of
   the other tactics. What the round computes is then written with the names of the round before.
2. The words of the contract are replaced by names and pairs of names, one round at a time, from the inside (`proveMatch`).
3. The contract is not unfolded as a whole but evaluated from the outside in, as far as the tests of the path decide it (`evaluate`). The premise
   is evaluated further at each head (`advance`). When it says that one of the next `n` rounds is the last, it is false after `n` failed tests, and
   the path is closed.
The evaluation from the outside in is that of `Rounds.lean` in ARM2Lean; here the numbers of the contract are pairs of words as well. -/
namespace CortexM.Prove
open Lean Meta Elab Tactic CortexM.Machine

/-- Seconds for a proof without rounds of a function that the run by rounds may help; 0: no limit. Every other function has none, whatever this says. -/
register_option cm.limit : Nat := { defValue := 0, descr := "seconds after which a proof that rounds may help ends its process" }
/-- What the messages of a proof say that has ended and that rounds may help. `tools/prove` reads it. -/
def roundsNote : String := "the run by rounds is next"

/-- Resident memory of this process in MB, 0 where the system does not say. -/
def residentMB : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/self/statm"
    return (((s.splitOn " ")[1]?.bind (·.toNat?)).getD 0) * 4 / 1024
  catch _ => return 0

/-- Write this and end the process. In a thread of its own, because output of the thread that runs a tactic is kept for its messages, which an ended
process never writes. -/
def endNow (s : String) : IO Unit := do
  let t ← IO.asTask (prio := .dedicated) do
    IO.eprintln s
    (← IO.getStderr).flush
    (IO.Process.exit 1 : IO Unit)
  discard <| IO.wait t

/-- End the process after so many seconds, or when it holds more than 3000 MB, about half of what a proof may use, unless the result is set before. An
interrupt would not do: the linear arithmetic of Lean never looks at one, and what a stopped run held would stay with the next one. -/
def endAfter (secs : Nat) (mb : Nat := 3000) : IO (IO.Ref Bool) := do
  let over ← IO.mkRef false
  discard <| IO.asTask (prio := .dedicated) do
    for _ in [0:secs * 5] do
      if (← over.get) || mb < (← residentMB) then break
      IO.sleep 200
    unless ← over.get do endNow s!"{roundsNote}: this proof has reached its limit"
  return over

/-- The premise as the contract states it, before it is out of sight: a definition of its own, so that no tactic takes it for a fact. -/
def Held (p : Prop) : Prop := p
theorem Held.mk {p : Prop} (h : p) : Held p := h

/-- The simp set for the contract of this proof. -/
initialize roundSet : IO.Ref (Option (Simp.Context × Simp.SimprocsArray)) ← IO.mkRef none
/-- Its recursive definitions. -/
initialize roundRecs : IO.Ref (Array Name) ← IO.mkRef #[]

/-- Targets of jumps back, read off the code, for the image of this proof. -/
initialize backTargets : IO.Ref (Option (Std.HashSet Nat)) ← IO.mkRef none

/-- Whether the instruction at `a` is a test. -/
def branches (a : Nat) : X Bool := do
  match ← peek a with
  | some (.b c _, _) => return !(c matches .al)
  | some (.cbz .., _) => return true
  | _ => return false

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

/-- Whether made-up inputs that satisfy all facts of the context make `c` true and others make it false. Then no tactic can decide `c` from these
facts, and the arithmetic need not be asked: it can take very long on a question without an answer. `false` says nothing. A name is an unknown, as it
is for the arithmetic; but one with a bound of its own gets the value that it stands for, or hardly any input would respect the bound.

A test such as `t % 2 ^ 32 < 16` holds for so few inputs that none of them is met by luck. If only one answer was seen, inputs with `t = 0` are
looked for, one unknown at a time: sums, products, `xor` and shifts to the left pass nothing on to lower bits, so its bits are settled from the lowest
up. -/
def openByExample (c : Expr) : MetaM Bool := do
  let facts ← (← visibleFacts).mapM fun d => instantiateMVars d.type
  let bounded (x : Expr) : Bool := facts.any fun t => t.isAppOfArity ``LE.le 4 && (t.getArg! 2) == wordNat x && (t.getArg! 3).nat?.isSome
  let ns := (← names).filter fun (x, _) => bounded x
  -- the values of `es` on `n` inputs, with these values of `x`
  let values (n : Nat) (x? : Option (Expr × Array Nat)) (es : Array Expr) : MetaM (Option (Array (Array Nat))) := do
    let act : Rounds.Ev (Option (Array (Array Nat))) := do
      if let some (x, vs) := x? then modify (·.insert x (some vs))
      for (x, v, _) in ns do
        let r ← Rounds.value v n Rounds.mixed
        if r.isSome then modify (·.insert x r)
      let mut out := #[]
      for e in es do
        let some vs ← Rounds.value e n Rounds.mixed | return none
        out := out.push vs
      return some out
    act.run' {}
  -- the answers that were seen: false, true
  let answers (n : Nat) (x? : Option (Expr × Array Nat)) : MetaM (Option (Bool × Bool)) := do
    let some vs ← values n x? (#[c] ++ facts) | return none
    let ok := (List.range n).filter fun k => (vs.extract 1 vs.size).all (·[k]! == 1)
    return some (ok.any (vs[0]![·]! == 0), ok.any (vs[0]![·]! == 1))
  let some (no, yes) ← answers 512 none | return false
  if no && yes then return true
  unless no || yes do return false
  let p := if c.isAppOfArity ``Not 1 then c.appArg! else c
  unless p.isAppOfArity ``LE.le 4 || p.isAppOfArity ``LT.lt 4 do return false
  let (a, b) := (p.appFn!.appArg!, p.appArg!)
  let some t := if a.nat?.isSome then some b else if b.nat?.isSome then some a else none | return false
  let n := 16
  let zeros (v : Nat) : Nat := if v == 0 then 64 else Id.run do
    let mut k := 0
    while v >>> k % 2 == 0 do k := k + 1
    return k
  for x in (← smallVars t).toList.take 8 do
    let some w := Rounds.width? (← instantiateMVars (← inferType x)) | continue
    if bounded x then continue
    let mut xs := (Array.range n).map (Rounds.mixed (.num `y (← x.fvarId!.getDecl).index) w)
    let mut now := #[]
    for i in [0:w + 1] do
      let some vs ← values n (some (x, xs)) #[t] | return false
      if i == 0 then now := vs[0]!; continue
      let other := xs.map (· ^^^ 2 ^ (i - 1))
      let some us ← values n (some (x, other)) #[t] | return false
      let better := (us[0]!.zip now).map fun (u, v) => decide (zeros u > zeros v)
      xs := (Array.range n).map fun k => if better[k]! then other[k]! else xs[k]!
      now := (Array.range n).map fun k => if better[k]! then us[0]![k]! else now[k]!
    unless now.any (· == 0) do continue
    let some (no', yes') ← answers n (some (x, xs)) | return false
    if (no || no') && (yes || yes') then
      cmLog fun _ => return "open by a zero"
      return true
  cmLog fun _ => return s!"one answer: {no} {yes} {← ppExpr c}"
  return false

/-- An upper bound of a word, if its operations keep it below 2^16. The value for unknowns with all bits set is tried first: a high half that is put
together from partial products is smaller than the bounds of its parts say. -/
partial def smallBound (v : Expr) : X (Option (Nat × Expr)) := do
  let some k := Rounds.bound? v | return none
  unless k < 1048576 do return none
  -- a word inside that is combined bit by bit is as good as any word
  let bits (t : Expr) : Bool := t.hasFVar && (t.isAppOfArity ``HXor.hXor 6 || t.isAppOfArity ``HAnd.hAnd 6 || t.isAppOfArity ``HOr.hOr 6) && Rounds.width? (t.getArg! 2) == some 32
  if let some t := v.find? fun t => t != v && bits t then
    return ← withLocalDeclD `y wordTy fun y => do
      let some (k, h) ← smallBound (v.replace fun e => if e == t then some y else none) | return none
      return some (k, (← mkLambdaFVars #[y] h).beta #[t])
  let prove (k : Nat) : X (Option (Nat × Expr)) := do
    return (← (omegaProve (leE (wordNat v) (mkNatLit k))).run #[]).1.map (k, ·)
  let easy ← numberUpper (wordNat v)
  let mut ones : Std.HashMap Expr (Option (Array Nat)) := {}
  for x in ← smallVars v do
    if let some w := Rounds.width? (← instantiateMVars (← inferType x)) then ones := ones.insert x (some (.replicate Rounds.samples (2 ^ w - 1)))
  let (top, _) ← (Rounds.value v).run ones
  if let some m := top.bind (·[0]?) then
    unless (easy.map (·.1)).any (· ≤ m) do if let some r ← prove m then return some r
  match easy with
  | some (u, h) => if u < 65536 then return some (u, mkExpectedPropHint h (leE (wordNat v) (mkNatLit u)))
  | none => pure ()
  if k < 65536 then prove k else return none

/-- The parts that are joined to a word. -/
partial def joined (e : Expr) : Array Expr :=
  if e.isAppOfArity ``HAppend.hAppend 6 then joined (e.getArg! 4) ++ joined (e.getArg! 5) else #[e]

/-- Which values of the state get names: whole words of the input, which the contract reads as numbers; computed values as well; or, at the end of a
path, only those that take more than one operation. -/
inductive Named where
  | inputs | all | atEnd
  deriving BEq

/-- Give the smallest of these values a name, then the next, until none is left. -/
partial def nameState (g : MVarId) (what : Named) (fuel : Nat := 64) : X MVarId := do
  -- a register may still have the sum of the shifted bytes of a word, where a copy in memory has the bytes joined: one form for both
  let sum? ← if what == .atEnd then pure none else g.withContext do
    let some w := wp? (← instantiateMVars (← g.getType)).consumeMData | return none
    for v in valuesOf w.r (mkConst ``Unit) w.C do
      unless v.isAppOfArity ``HAdd.hAdd 6 || v.isAppOfArity ``HOr.hOr 6 do continue
      let vs := (collectFVars {} v).fvarIds
      unless vs.size == 4 && (← vs.allM fun x => return Rounds.width? (← instantiateMVars (← x.getType)) == some 8) do continue
      let r ← sv v
      if r.expr.isAppOfArity ``HAppend.hAppend 6 then return some (v, r.expr, ← r.getProof)
    return none
  if let some (v, v', h) := sum? then
    let g ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let f ← withLocalDeclD `x wordTy fun x => do mkLambdaFVars #[x] (ty.replace fun e => if e == v then some x else none)
      g.replaceTargetEq (f.beta #[v']) (← mkExpectedTypeHint (← mkCongrArg f h) (← mkEq ty (f.beta #[v'])))
    if fuel > 0 then return ← nameState g what (fuel - 1)
  let next? ← g.withContext do
    let some w := wp? (← instantiateMVars (← g.getType)).consumeMData | return none
    -- addresses are not computed values
    let mut bases : Std.HashSet FVarId := {}
    for s in listElems w.G do for x in (collectFVars {} (s.getAppArgs[2]!)).fvarIds do bases := bases.insert x
    let known := (← names).foldl (fun (s : Std.HashSet FVarId) (x, _) => s.insert x.fvarId!) {}
    let computed (v : Expr) : Bool :=
      let n := Rounds.ops v
      (n ≥ 2 || what == .all && n ≥ 1 && (v.find? fun e => e.isFVar && known.contains e.fvarId!).isSome) &&
        (v.find? fun e => e.isFVar && bases.contains e.fvarId!).isNone
    let mut out : Array Expr := #[]
    for v in valuesOf w.r (mkConst ``Unit) w.C do
      -- a word of the input may be combined with another one in the same few steps that load it
      if what != .atEnd then
        for t in Rounds.subterms v fun t => t != v && t.isAppOfArity ``HAppend.hAppend 6 && Rounds.width? (t.getArg! 2) == some 32 && (joined t).all (·.isFVar) do
          out := out.push t
      if what == .inputs && !v.isAppOfArity ``HAppend.hAppend 6 then continue
      unless (← widthOf? v) == some 32 do continue
      if (v.find? fun e => e.isAppOf ``Mem.read).isSome then
        -- a value from a table: its index
        for t in Rounds.subterms v fun t => t.isAppOfArity ``Mem.read 3 && !t.appArg!.hasLooseBVars do
          if let (``HAdd.hAdd, #[_, _, _, _, i, _]) := t.appArg!.getAppFnArgs then
            if what != .inputs && Rounds.ops i ≥ 1 && (i.find? fun e => e.isFVar && bases.contains e.fvarId!).isNone then out := out.push i
      else if what != .inputs && computed v || what != .atEnd && v.isAppOfArity ``HAppend.hAppend 6 then out := out.push v
    return out.foldl (init := none) fun (m : Option Expr) v => match m with
      | some u => if v.approxDepth < u.approxDepth then some v else m
      | none => some v
  let some v := next? | return g
  if fuel == 0 then return g
  -- a small bound stays known: the word can be the index of a table
  let bound ← g.withContext <| smallBound v
  -- the facts that speak of the value get the name, too
  let facts ← g.withContext do
    return (← visibleFacts).filterMap fun d => if (d.type.find? (· == v)).isSome then some d.fvarId else none
  let ns ← g.withContext do facts.mapM (·.getUserName)
  let (_, g) ← g.revert facts (preserveOrder := true)
  let g ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let P ← withLocalDeclD `x wordTy fun x => do mkLambdaFVars #[x] (ty.replace fun e => if e == v then some x else none)
    let all ← withLocalDeclD `n wordTy fun x => do withLocalDeclD `__name (← mkEq x v) fun h => do
      mkForallFVars #[x, h] (P.beta #[x])
    let m ← mkFreshExprSyntheticOpaqueMVar all
    g.assign (mkApp4 (mkConst ``name_it) wordTy v P m)
    return m.mvarId!
  let (x, g) ← g.intro1P
  let (h, g) ← g.intro1P
  hide g h
  let (_, g) ← g.introN facts.size ns.toList
  let g ← match bound with
    | none => pure g
    | some (k, hk) => g.withContext do
      let f ← mkLambdaFVars #[mkFVar x] (leE (wordNat (mkFVar x)) (mkNatLit k))
      let hk ← mkAppM ``Eq.mpr #[← mkCongrArg f (mkFVar h), hk]
      return (← (← g.assert `hbnd (leE (wordNat (mkFVar x)) (mkNatLit k)) hk).intro1P).2
  cmLog fun _ => return s!"named{if bound.isSome then ", small" else ""}"
  nameState g what (fuel - 1)

/-- Statements about one round that are proved so far, or could not be proved. Leaves share them. -/
initialize provedRounds : IO.Ref (Std.HashMap Expr (Option Name)) ← IO.mkRef {}

/-- Conditions that the facts of a path have decided. The paths that leave the loop later have these facts, too. -/
initialize decidedRounds : IO.Ref (Std.HashMap Expr (Bool × Expr × Array FVarId × Array (Name × Expr))) ← IO.mkRef {}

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
    | some ``HXor.hXor => some (if low then ``lowHalf_xor else ``both_xor, ``BitVec.xor_comm)
    | some ``HAnd.hAnd => some (if low then ``lowHalf_and else ``both_and, ``BitVec.and_comm)
    | some ``HOr.hOr => some (if low then ``lowHalf_or else ``both_or, ``BitVec.or_comm)
    | _ => none) | return none
  unless u.getAppNumArgs == 6 do return none
  let (some (a, b), some (c, d)) := (half? (u.getArg! 4), half? (u.getArg! 5)) | return none
  let want ← mkEq t m
  let h := mkAppN (mkConst n) #[a, b, c, d]
  let some (_, _, r) := (← inferType h).eq? | return none
  -- each half in the order that the word has
  let order (x y : Expr) : MetaM (Option Expr) := do
    if ← withReducibleAndInstances (isDefEq x y) then return some (← mkEqRefl x)
    let h := mkApp3 (mkConst comm) (mkNatLit 32) (x.getArg! 4) (x.getArg! 5)
    let some (_, _, x') := (← inferType h).eq? | return none
    if ← withReducibleAndInstances (isDefEq x' y) then return some h else return none
  let word? (e : Expr) : Option Expr := if e.isAppOfArity ``BitVec.toNat 2 then some e.appArg! else none
  if low then
    let (some x, some y) := (word? r, word? m) | return none
    let some k ← order x y | return none
    return some (mkExpectedPropHint (← mkEqTrans h (← mkCongrArg (mkApp (mkConst ``BitVec.toNat) (mkNatLit 32)) k)) want)
  let (some (x, y), some (x', y')) := (half? r, half? m) | return none
  let (some k, some k') := (← order x x', ← order y y') | return none
  return some (mkExpectedPropHint (← mkEqTrans h (← mkAppM ``pair_congr #[k, k'])) want)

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
  -- a name of another thread may be a different lemma here
  | some (some n) => if ((← getEnv).find? n).any (·.type == stmt) then return ← done n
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
    let sums (e : Expr) : MetaM (Expr × Expr) := do
      unless (e.find? fun e => e.isAppOf ``HOr.hOr || e.isAppOf ``BitVec.ofBool).isSome do return (e, ← mkEqRefl e)
      let ts ← ({} : SimpTheorems).addConst ``funnel
      let ts ← ts.addConst ``funnel'
      let ts ← ts.addConst ``funnel1
      let ts ← ts.addConst ``borrow_bit
      let r := (← simp e (← Simp.mkContext (simpTheorems := #[ts]) (congrTheorems := ← getSimpCongrTheorems)) #[← Simp.getSimprocs]).1
      return (r.expr, ← r.getProof)
    let (t', ht) ← do
      let (t1, h1) ← sums t'
      pure (t1, ← mkEqTrans ht h1)
    let (m0, hm) ← sums m'
    let hm ← mkEqSymm hm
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

/-- `f x .. = true` for the premise or the conclusion `f` of a contract, opened up to the first case that is not decided by the shape of the
input, with the proof of the equation. The recursive definitions `recs` are unknown functions in that proof: the kernel would otherwise compute
with them where it only has to unfold `f`. -/
def openContract (T : Expr) (recs : Array Name) : MetaM (Expr × Expr) := do
  let same := (T, ← mkEqRefl T)
  let some (ty, e, tr) := T.eq? | return same
  let f := e.getAppFn
  unless e.isAppOfArity ``CC2Lean.Contract.pre 2 || e.isAppOfArity ``CC2Lean.Contract.post 3 do return same
  let xs := e.getAppArgs.extract 1 e.getAppNumArgs
  let fc := mkApp f (e.getArg! 0)
  -- the function itself
  let some c ← delta? (e.getArg! 0) | return same
  let some v := (← whnfCore (mkProj ``CC2Lean.Contract (if e.isAppOf ``CC2Lean.Contract.pre then 0 else 1) c)).constName? | return same
  let L := (← getConstInfoDefn v).value
  let rs := recs.filter fun n => (L.find? (·.isConstOf n)).isSome
  let decls : Array (Name × (Array Expr → MetaM Expr)) ← rs.mapM fun n => do
    let ty := (← getConstInfo n).type
    return (`f, fun _ => pure ty)
  let (R, h) ← withLocalDeclsD decls fun ys => do
    let L' := L.replace fun t => match t.constName?.bind rs.idxOf? with | some i => ys[i]? | none => none
    let l := L'.beta xs
    let r ← whnfCore l
    let pf := mkExpectedPropHint (← mkEqRefl r) (← mkEq l r)
    let cs := rs.map (mkConst ·)
    return ((← mkLambdaFVars ys r).beta cs, mkAppN (← mkLambdaFVars ys pf) cs)
  let mut h1 := mkExpectedPropHint (← mkEqRefl L) (← mkEq fc L)
  for x in xs do h1 ← mkCongrFun h1 x
  let h ← mkEqTrans (mkExpectedPropHint h1 (← mkEq e (L.beta xs))) h
  let g ← withLocalDeclD `b ty fun b => do mkLambdaFVars #[b] (← mkEq b tr)
  let R ← mkEq R tr
  return (R, mkExpectedPropHint (← mkCongrArg g h) (← mkEq T R))

/-- A statement of the contract, evaluated from the outside in as far as the facts of the path go. A conditional between cases is replaced by one of
them if the facts decide its condition; if not, it stays whole and nothing inside it is looked at, so the rounds that the path has not
seen are not unfolded. A number is replaced by the word or the pair of words of the run that has the same values on made-up inputs, if the
equation can be proved. -/
def evaluate (prove : Expr → Y (Option Expr)) (T : Expr) (ctx : Simp.Context) (procs : Simp.SimprocsArray) (premise : Bool := false) (state : Array Expr := #[]) : X Simp.Result := do
  let cx ← read
  let ns ← names
  let mut seeds : Std.HashMap Expr (Option (Array Nat)) := {}
  for (x, v, _) in ns do
    let (r, c) ← (Rounds.value v).run seeds
    seeds := c.insert x r
  let isWord (e : Expr) : Bool := e.hasFVar && (match e.getAppFn.constName? with
    | some c => [``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HXor.hXor, ``HAnd.hAnd, ``HOr.hOr, ``HAppend.hAppend, ``HShiftRight.hShiftRight, ``HShiftLeft.hShiftLeft, ``BitVec.setWidth,
        ``BitVec.extractLsb'].contains c
    | none => false)
  -- the words that the contract may speak of: names, the newest first, then the inputs and the words of the facts and of `T`, the largest first
  let mut words : Array Expr := (ns.map (·.1)).reverse
  for d in ← getLCtx do
    if !d.isImplementationDetail && !words.contains d.toExpr then if Rounds.width? (← instantiateMVars d.type) == some 32 then words := words.push d.toExpr
  for e in #[T] ++ state ++ (← (← visibleFacts).mapM fun d => instantiateMVars d.type) ++ ns.map (·.2.1) do
    for t in (Rounds.subterms e isWord).reverse do
      if (← (do try widthOf? t catch _ => return none : MetaM (Option Nat))) == some 32 then unless words.contains t do words := words.push t
  let mut table : Std.HashMap (Array Nat) (Array Expr) := {}
  for x in words do
    let (r, c) ← (Rounds.value x).run seeds
    seeds := c
    let some vs := r | continue
    -- a word with few values could be equal to half a number by chance
    if vs.toList.eraseDups.length < 4 then continue
    let old := table.getD vs #[]
    if old.size < 3 then table := table.insert vs (old.push x)
  let table' := table
  let cache ← IO.mkRef seeds
  let failed ← IO.mkRef ({} : Std.HashSet Expr)
  -- what was replaced by a word or a pair: the number before, and the equation
  let before ← IO.mkRef ({} : Std.HashMap Expr (Expr × Expr))
  -- the words with the value of a number, and the proof
  let word? (t : Expr) : MetaM (Option (Expr × Expr)) := do
    if (← failed.get).contains t then return none
    -- the first bytes of a number that is read from the input: only a whole word is matched
    if t.isAppOfArity ``HAdd.hAdd 6 && (t.getArg! 4).isAppOfArity ``BitVec.toNat 2 && ((t.getArg! 4).getArg! 0).nat? == some 8 && (Rounds.bound? t).any (· < 16777216) then return none
    let (r, c) ← (Rounds.value t).run (← cache.get)
    cache.set c
    let some vs := r | return none
    -- a number with few values could be equal to another by chance
    if vs.toList.eraseDups.length < 4 then return none
    let some top := Rounds.bound? t | return none
    let low := vs.map (· % 4294967296); let high := vs.map (· / 4294967296)
    let some xs := table'[low]? | return none
    let ms ← if top < 4294967296 then pure (xs.map wordNat) else do
      if top ≥ 18446744073709551616 then return none
      let some ys := table'[high]? | return none
      pure ((ys.flatMap fun y => xs.map fun x => pairE x y).extract 0 4)
    if ms.contains t then return none
    for m in ms do
      if let some h ← ((proveMatch prove ns t m).run cx).run' {} then
        before.modify (·.insert m (t, h))
        return some (m, h)
    -- the words inside say nothing about what they were: once more with the numbers that they stand for
    let old ← before.get
    let mut u := t; let mut pu ← mkEqRefl t   -- u = t
    for (m, n, h) in old do
      unless m.isAppOfArity ``HAdd.hAdd 6 && (u.find? (· == m)).isSome do continue
      let f ← withLocalDeclD `z (mkConst ``Nat) fun z => do mkLambdaFVars #[z] (u.replace fun e => if e == m then some z else none)
      let u' := f.beta #[n]
      pu ← mkEqTrans (mkExpectedPropHint (← mkCongrArg f h) (← mkEq u' u)) pu
      u := u'
    if u != t then
      for m in ms do
        if let some h ← ((proveMatch prove ns u m).run cx).run' {} then
          let h ← mkEqTrans (← mkEqSymm pu) h
          before.modify (·.insert m (t, h))
          return some (m, h)
    failed.modify (·.insert t)
    return none
  let decide (c : Expr) : MetaM (Option (Bool × Expr)) := do
    let t0 ← IO.monoMsNow
    if let some (b, h, xs, ns) := (← decidedRounds.get)[c]? then
      -- the lemmas of another thread are not known here
      let lctx ← getLCtx; let env ← getEnv
      if xs.all (lctx.contains ·) && ns.all fun (n, t) => (env.find? n).any (·.type == t) then return some (b, h)
    -- a condition that no fact speaks of is open
    let vs := (collectFVars {} c).fvarSet
    let facts ← visibleFacts
    -- a fact about the name of a value that the test was made from: what the name stands for, if that is about the words of `c`
    let mut more : Array (Expr × Expr) := #[]
    for d in facts do
      let P ← instantiateMVars d.type
      let mut P' := P
      let mut pf := d.toExpr
      for (x, v, h) in ns.reverse do
        if P'.containsFVar x.fvarId! && !vs.contains x.fvarId! && v.hasAnyFVar vs.contains then
          pf ← mkEqMP (← mkCongrArg (← mkLambdaFVars #[x] P') (mkFVar h)) pf
          P' := P'.replaceFVar x v
          pf := mkExpectedPropHint pf P'
      if P' != P then more := more.push (P', pf)
    -- the other way round: what the names in `c` stand for
    let mut c' := c; let mut pc ← mkEqRefl c   -- c = c'
    for (x, v, h) in ns.reverse do
      if c'.containsFVar x.fvarId! && facts.any fun d => (collectFVars {} d.type).fvarIds.any fun y => v.containsFVar y then
        pc ← mkEqTrans pc (← mkCongrArg (← mkLambdaFVars #[x] c') (mkFVar h))
        c' := c'.replaceFVar x v
        pc := mkExpectedPropHint pc (← mkEq c c')
        break
    unless c' != c || !more.isEmpty || facts.any fun d => d.type.hasAnyFVar vs.contains do return none
    let all ← getLCtx
    let wide := (collectFVars {} c').fvarSet
    -- Only the facts about the words of `c` first. Each round leaves a fact, and the arithmetic looks at the cases of all of them together.
    let far := facts.filter fun d => !(collectFVars {} d.type).fvarIds.all fun x => vs.contains x || wide.contains x
    let close := far.foldl (fun (l : LocalContext) d => l.erase d.fvarId) all
    let run (c : Expr) : MetaM Decision := do
      if ← openByExample c then return .open_
      return (← (((decideP c).run #[]).run cx).run' {}).1
    let plain (c : Expr) : MetaM Decision := do
      -- hypotheses that were added since `all` stay
      let now := (← getLCtx).foldl (fun (l : LocalContext) d => if all.contains d.fvarId then l else l.addDecl d) close
      let r ← withLCtx now (← getLocalInstances) (run c)
      if !(r matches .open_) || far.isEmpty || facts.size > 6 then return r
      run c
    let _ : Inhabited Decision := ⟨.open_⟩
    let first ← if more.isEmpty then
        if facts.any fun d => d.type.hasAnyFVar vs.contains then plain c else pure .open_
      else withLocalDeclsD (more.map fun (P, _) => (`hname, fun _ => pure P)) fun hs => do
        let close (h : Expr) : MetaM Expr := return (← mkLambdaFVars hs h).beta (more.map (·.2))
        match ← plain c with
        | .yes h => return Decision.yes (← close h)
        | .no h => return Decision.no (← close h)
        | .open_ => return Decision.open_
    let r ← match first with
      | .yes h => pure (Decision.yes h)
      | .no h => pure (Decision.no h)
      | .open_ => if c' == c then pure Decision.open_ else match ← plain c' with
        | .yes h => pure (Decision.yes (← mkEqTrans pc h))
        | .no h => pure (Decision.no (← mkEqTrans pc h))
        | .open_ => pure Decision.open_
    cmLog fun _ => return s!"condition: {match r with | .yes _ => "yes" | .no _ => "no" | .open_ => "open"} in {(← IO.monoMsNow) - t0} ms"
    let out : Option (Bool × Expr) := match r with
      | .yes h => some (true, h)
      | .no h => some (false, h)
      | .open_ => none
    if let some (b, h) := out then
      let h ← instantiateMVars h
      unless h.hasMVar do
        let env ← getEnv
        let ns := h.getUsedConstants.filterMap fun n => (env.find? n).map (n, ·.type)
        decidedRounds.modify (·.insert c (b, h, (collectFVars {} h).fvarIds, ns))
    return out
  -- conditionals that stay whole, and what is made of them
  let stuck ← IO.mkRef ({} : Std.HashSet Expr)
  let asked ← IO.mkRef ({} : Std.HashMap Expr (Option (Bool × Expr)))
  let base := Simp.mkDefaultMethodsCore procs
  let simple (α : Expr) : Bool := α.isConstOf ``Nat || α.isAppOf ``BitVec || α.isConstOf ``Int
  let recs ← roundRecs.get
  -- what goes on with the rounds: everything else is evaluated as usual
  let goesOn (e : Expr) : Bool := (e.find? fun t => t.isConst && recs.contains t.constName!).isSome
  -- whether the facts decide `c`, with a proof of `c = True` or `c = False`
  let ask (c : Expr) : SimpM (Option (Bool × Expr)) := do
    let r ← Simp.simp c
    if r.expr.isConstOf ``True then return some (true, ← r.getProof)
    if r.expr.isConstOf ``False then return some (false, ← r.getProof)
    let h? ← match (← asked.get)[r.expr]? with
      | some h? => pure h?
      | none => do
        let h? ← decide r.expr
        asked.modify (·.insert r.expr h?)
        pure h?
    h?.mapM fun (b, h) => do return (b, ← mkEqTrans (← r.getProof) h)
  let pre (e : Expr) : SimpM Simp.Step := do
    if e.isAppOfArity ``ite 5 && !e.hasLooseBVars then
      let #[α, c, d, a, b] := e.getAppArgs | return .continue
      if goesOn e || !(simple α || α.isAppOf ``Prod) then
        let us := e.getAppFn.constLevels!
        match ← ask c with
        | some (true, h) => return .visit { expr := a, proof? := some (mkAppN (mkConst ``case_yes us) #[α, c, d, a, b, h]) }
        | some (false, h) => return .visit { expr := b, proof? := some (mkAppN (mkConst ``case_no us) #[α, c, d, a, b, h]) }
        | none =>
          stuck.modify (·.insert e)
          return .done { expr := e }
      if let some (b', h) ← ask c then
        let us := e.getAppFn.constLevels!
        if b' then return .visit { expr := a, proof? := some (mkAppN (mkConst ``case_yes us) #[α, c, d, a, b, h]) }
        return .visit { expr := b, proof? := some (mkAppN (mkConst ``case_no us) #[α, c, d, a, b, h]) }
      -- a pair that is chosen by a condition is a pair of numbers that are
      if let (``Prod.mk, #[_, _, a1, a2]) := a.getAppFnArgs then if let (``Prod.mk, #[_, _, b1, b2]) := b.getAppFnArgs then
        let (``Prod, #[A, B]) := α.getAppFnArgs | return .continue
        let h ← mkAppOptM ``ite_pair #[some A, some B, some c, some d, some a1, some b1, some a2, some b2]
        let some (_, _, r) := (← inferType h).eq? | return .continue
        return .visit { expr := r, proof? := some h }
    -- one more round, or not
    if e.isAppOfArity ``or 2 && !e.hasLooseBVars && goesOn e.appArg! then
      let a := e.appFn!.appArg!; let b := e.appArg!
      match ← ask (← mkEq a (mkConst ``true)) with
      | some (true, h) => return .done { expr := mkConst ``true, proof? := some (mkApp3 (mkConst ``or_yes) a b h) }
      | some (false, h) => return .visit { expr := b, proof? := some (mkApp3 (mkConst ``or_no) a b h) }
      | none =>
        stuck.modify (·.insert e)
        return .done { expr := e }
    base.pre e
  let logic : List Name := [``and, ``or, ``not, ``And, ``Or, ``Not, ``Eq]
  let post (e : Expr) : SimpM Simp.Step := do
    let st ← stuck.get
    if !st.isEmpty then
      if st.contains e then return .done { expr := e }
      if let some (_, a, _) := e.eq? then if st.contains a then
        stuck.modify (·.insert e)
        return .done { expr := e }
      if e.isApp && !(e.getAppFn.constName?.any logic.contains) && e.getAppArgs.any st.contains then
        stuck.modify (·.insert e)
        return .done { expr := e }
    if Rounds.isNumber e && !e.hasLooseBVars then
      if let some (m, h) ← word? e then return .done { expr := m, proof? := some h }
    base.post e
  let r := (← Simp.main T ctx (methods := { base with pre, post })).1
  -- The last test stands alone. If it is open it is kept as the contract writes it: what the tests to come say is about its words.
  if premise && !goesOn r.expr && !r.expr.isConstOf ``True && !r.expr.isConstOf ``False then
    if let some (b, h) ← decide r.expr then
      let r' : Simp.Result := { expr := mkConst (if b then ``True else ``False), proof? := some h }
      return ← r.mkEqTrans r'
    return { expr := T }
  return r

/-- The premise of the contract, evaluated as far as the path has come. `none` if it is false, so that the path is closed. -/
def advance (prove : Expr → Y (Option Expr)) (g : MVarId) : X (Option MVarId) := g.withContext do
  let some d := (← getLCtx).decls.toList.reduceOption.find? fun d => d.isImplementationDetail && d.userName.eraseMacroScopes == `__held | return g
  let some (ctx, procs) ← roundSet.get | return g
  let t0 ← IO.monoMsNow
  let state := match wp? (← instantiateMVars (← g.getType)).consumeMData with | some w => valuesOf w.r (mkConst ``Unit) w.C | none => #[]
  let r ← evaluate prove (← instantiateMVars d.type) ctx procs (premise := true) (state := state)
  cmLog fun _ => return s!"premise in {(← IO.monoMsNow) - t0} ms{if r.expr.isConstOf ``False then ", excludes another round" else ""}"
  let some p := r.proof? | return g
  let h ← mkEqMP p d.toExpr
  if r.expr.isConstOf ``False then
    g.assign (← mkFalseElim (← g.getType) h)
    return none
  let (h', g') ← (← g.assert `__held r.expr h).intro1P
  hide g' h'
  return some (← g'.tryClear d.fvarId)

end CortexM.Prove
