import CortexM.Prove.Drive
/-!
Loop summaries for the executor (lemmas in `Loop.lean`).

At the first instruction of a loop, the plan of a summary is found by trial runs of one iteration, which are thrown away:
1. From the state before the loop: how much each register grows, and where the iteration stores. A register that doesn't grow by a constant
   is a function of the index, if step 2 finds one that also gives its value before the loop, or can hold anything at the head.
2. From the state after `i` iterations: the conditions under which the run stays in the loop. Each is linear in `i` and gives a bound
   on `i`, tried as an invariant.
3. The same with the invariants: they hold for `i + 1`, every access is inside its segment, and the values that are stored are functions
   of `i` and of what is known before the loop.
The rule is the last resort: a run goes without it first. It is used when that run fails, or when a path comes back to a loop whose exit was open, the
loop has a plan and nothing bounds its iterations by `unrollLimit`. If a step above fails, the loop is unrolled. A plan is only a guess: `startLoop` and `closeLoop` prove what they claim with `count_up`.
-/
namespace CortexM.Prove
open Lean Meta Elab Tactic CortexM.Machine

initialize codeCache : IO.Ref (Std.HashMap Nat (Option (Instr × Nat))) ← IO.mkRef {}
/-- What the proof did about loops, for its last message. -/
structure LoopStat where
  /-- heads at which a summary was used -/
  used : List Nat := []
  trials : Nat := 0
  /-- how often one path left the same branch open, at most -/
  opens : Nat := 0
  deriving Inhabited
initialize loopStat : IO.Ref LoopStat ← IO.mkRef {}
/-- Loops with at most so many iterations are unrolled, one path for each, as long as that works. For several loops in a row the numbers
multiply. -/
def unrollLimit : Nat := 64
/-- Trial runs so far for a branch, in the run without summaries. A few are enough. -/
initialize asked : IO.Ref (Std.HashMap Nat Nat) ← IO.mkRef {}

def peek (a : Nat) : X (Option (Instr × Nat)) := do
  if let some r := (← codeCache.get)[a]? then return r
  let r := (instr (← read).image (BitVec.ofNat 32 a)).map fun (i, l) => (i, l.toNat)
  codeCache.modify (·.insert a r)
  return r

/-- The last of the next instructions that jumps back to `h`, and the number of instructions up to it. A body that calls a function, or that
has more than a few branches, has no summary: this is known before any trial run. -/
def lastBranch? (h : Nat) : X (Option (Nat × Nat)) := do
  let mut a := h; let mut last : Option (Nat × Nat × Nat) := none; let mut branches := 0
  for n in [1:65] do
    let some (i, len) ← peek a | break
    match i with
    | .b _ d =>
      branches := branches + 1
      if (a + 4 + d.toNat) % 2 ^ 32 == h then last := some (a, n, branches)
    | .cbz .. => branches := branches + 1
    | .bl .. | .blx .. | .tb .. => break
    | _ => pure ()
    a := a + len
  let some (e, n, k) := last | return none
  return if k ≤ 4 then some (e, n) else none

/-- Whether the image has a loop that a summary could be about. Read off the code alone: what the threads of a run have seen so far
depends on their timing. -/
def anyLoop : X Bool := do
  for c in (← read).image.code do
    let mut a := c.base.toNat
    while a < c.base.toNat + c.size do
      match ← peek a with
      | some (.b _ d, len) =>
        let h := (a + 4 + d.toNat) % 2 ^ 32
        if h ≤ a && c.base.toNat ≤ h then if (← lastBranch? h).isSome then return true
        a := a + len
      | some (_, len) => a := a + max len 2
      | none => a := a + 2
  return false

/-- The loops that the goal is in: the newest hypothesis, first and last instruction. -/
def insideLoop? (g : MVarId) : MetaM (Option (LocalDecl × Nat × Nat)) := do
  let mut out := none
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    if d.type.isAppOfArity ``Again 3 then
      let a := d.type.getAppArgs
      if let (some h, some e) := (natLit? a[0]!, natLit? a[1]!) then out := some (d, h, e)
  return out

structure Store where
  /-- offset in the segment at the start, a number -/
  off : Expr
  bytes : Nat
  sz : Expr

structure Plan where
  /-- growth of each register per iteration; `none`: anything -/
  steps : Array (Option Nat)
  /-- registers that don't grow but are a function of the index, such as the byte that the next iteration looks at -/
  funs : Array (Option Expr) := #[]
  /-- for each segment -/
  stores : Array (Option Store)
  /-- the value stored in iteration `i`, as a function -/
  vals : Array (Option Expr)
  /-- what holds at the head after `i` iterations, as functions -/
  invs : Array Expr

/-- Whether register `k` can hold anything at the head. -/
def Plan.free (p : Plan) (k : Nat) : Bool := p.steps[k]!.isNone && (p.funs[k]?.join).isNone

def linExpr (e : Expr) : Expr :=
  let (l, s) := (parseLin e).run {}
  buildLin s.atoms (polyOf l s.atoms.size)

/-- `e` as a number, if it is one after linear arithmetic. -/
def linConst? (e : Expr) : Option Nat := wordLit? (linExpr e)

/-- `Mm.get` with the function of the filled part. -/
def filledE (s : Store) (n : Expr) (g : Expr) (c0 : Expr) : Expr :=
  mkApp (mkConst ``Mm.base) (mkApp4 (mkConst ``fill) s.off (natMul s.bytes n) g (mkApp (mkConst ``Mm.get) c0))
def genE (s : Store) (v : Expr) : Expr := mkApp2 (mkConst ``gen) (mkNatLit s.bytes) v
def noWrap (i : Expr) : Expr := ltE (nAdd (wordNat i) 1) (mkNatLit 4294967296)

/-- Registers and memory after `i` iterations. -/
def Plan.state (p : Plan) (w : WPv) (i : Expr) (ts : Array Expr) (gs : Array Expr) : MetaM WPv := do
  let rs := w.r.getAppArgs
  let mut out := rs; let mut t := 0
  for k in [0:rs.size] do
    match p.steps[k]! with
    | some 0 => pure ()
    | some d => out := out.set! k (linExpr (wAdd rs[k]! (wMul (wordLit d) i)))
    | none =>
      if let some f := p.funs[k]?.join then out := out.set! k (mkApp f i).headBeta
      else out := out.set! k ts[t]!; t := t + 1
  let cs := (listElems w.C).mapIdx fun k c => match p.stores[k]! with
    | none => c
    | some s => filledE s (wordNat i) gs[k]! c
  return { w with r := mkAppN w.r.getAppFn out, C := ← mkListLit (mkConst ``Mm) cs.toList }

def Plan.names (p : Plan) : Array Name := Id.run do
  let mut out := #[]
  for k in [0:p.steps.size] do if p.free k then out := out.push (Name.mkSimple s!"t{k}")
  return out

/-- Work in the context of iteration `i`: index, flags, registers that can hold anything, and what the loop has stored, if `vals` doesn't
give it. -/
def Plan.inside {α} [Inhabited α] (p : Plan) (w : WPv) (known : Bool) (k : Expr → Expr → Array Expr → WPv → X α) : X α :=
  withLocalDeclD `i wordTy fun i => withLocalDeclD `fl (mkConst ``Flags) fun fl =>
  withLocalDeclsD (p.names.map fun n => (n, fun _ => pure wordTy)) fun ts => do
    let byteFn ← mkArrow (mkConst ``Nat) (mkApp (mkConst ``BitVec) (mkNatLit 8))
    withLocalDeclsD (p.stores.mapIdx fun k _ => (Name.mkSimple s!"stored{k}", fun _ => pure byteFn)) fun gs => do
      let gs := gs.mapIdx fun k g => match p.stores[k]!, p.vals[k]! with
        | some s, some v => if known then genE s v else g
        | _, _ => g
      k i fl ts { (← p.state w i ts gs) with f := fl }

/-- One iteration in all ways. `back` sees the states that arrive at the head again, with the conditions on the way. Returns the number
of ways out. -/
partial def probe (h last len : Nat) (g : MVarId) (back : WPv → Array Expr → X Unit) : X Nat := do
  -- each instruction on a few paths
  let fuel ← IO.mkRef (4 * len)
  let rec go (g : MVarId) (first : Bool) (conds : Array Expr) : X Nat := do
    let some w := wp? (← instantiateMVars (← g.getType)).consumeMData | throwError "not a state"
    let some a := wordLit? w.pc | return 1
    unless first do
      if a == h then g.withContext (back w conds); return 0
      if a < h || a > last then return 1
    if (← fuel.get) == 0 then throwError "long iteration"
    fuel.modify (· - 1)
    modify fun s => { s with want := none, fresh := #[], loops := false }
    let some new ← stepWP g w | return 1
    let fresh := (← get).fresh
    let mut out := 0
    for g in new do
      let conds ← match fresh.find? (·.1 == g) with
        | some (_, f) => g.withContext do return conds.push (← instantiateMVars (← f.getType))
        | none => pure conds
      out := out + (← go g false conds)
    return out
  go g true #[]

/-- The stores on top of `c0`. -/
partial def newStores (c0 c : Expr) (acc : Array (Expr × Expr × Expr) := #[]) : Option (Array (Expr × Expr × Expr)) :=
  if c == c0 then some acc else
  match c.getAppFnArgs with
  | (``Mm.wr, #[o, s, v, c']) => newStores c0 c' (acc.push (o, s, v))
  | _ => none

/-- `x` with `i` alone, up to the sign: from `x = 0` follows `i = T`. -/
def solveFor? (x i : Expr) : Option Expr := do
  let (l, s) := (parseLin x).run {}
  let p := polyOf l s.atoms.size
  let k ← s.atoms.findIdx? (· == i)
  guard (s.atoms.zipIdx.all fun (a, j) => j == k || !a.containsFVar i.fvarId!)
  let rest := buildLin s.atoms (p.set! (k + 1) 0)
  if p[k + 1]! == 1 then return linExpr (wNeg rest)
  if p[k + 1]! == 2 ^ 32 - 1 then return rest
  none

/-- Bounds on `i` that the condition to stay in the loop suggests, for iteration `i` at the head. `none`: not a condition on `i` alone. -/
def boundsFrom (P i : Expr) : MetaM (Option (Array Expr)) := do
  let (neg, p) := match P.not? with | some p => (true, p) | none => (false, P)
  let word (x : Expr) : MetaM Bool := return (← widthOf? x) == some 32
  match p.getAppFnArgs with
  | (``Eq, #[_, a, b]) =>
    -- bytes before the first `b` of a list
    if let (true, (``List.getD, #[_, l, j, _])) := (neg, a.getAppFnArgs) then
      let some first ← idxOf? l b | return none
      -- `i` itself, too: `i + 1` alone may be small because it wraps
      return some #[leE j first, leE (wordNat i) first]
    unless neg && (← word a) do return none
    let some T := solveFor? (wSub a b) i | return none
    return some #[leE (wordNat i) (wordNat T)]
  | (n, #[_, _, a, b]) =>
    unless n == ``LT.lt || n == ``LE.le do return none
    unless ← word a do return none
    -- `x < y`, or `x ≤ y`
    let strict := (n == ``LT.lt) != neg
    let (x, y) := if neg then (b, a) else (a, b)
    let lin (x : Expr) : Bool := !x.containsFVar i.fvarId! || (solveFor? x i).isSome
    unless lin x && lin y do return none
    let before (x : Expr) := wordNat (linExpr (x.replaceFVar i (wSub i (wordLit 1))))
    let prev := if strict then ltE (before x) (before y) else leE (before x) (before y)
    return some (#[prev, leE (wordNat x) (wordNat y)] ++ if y.containsFVar i.fvarId! then #[] else #[leE (wordNat i) (wordNat y)])
  | _ => return none

/-- A literal bound on the index of at least 32. Only the run with summaries asks: from there on a summary is cheaper than the iterations. -/
def longCount (b : Expr) : Bool :=
  (b.find? fun e => e.isAppOfArity ``LE.le 4 && (offNat? e.appArg!).any (fun n => decide (32 ≤ n))).isSome
where
  offNat? (e : Expr) : Option Nat := natLit? e <|> if e.isAppOfArity ``BitVec.toNat 2 then wordLit? e.appArg! else none

/-- Find a plan by trial runs. The state is as before afterwards. -/
partial def planLoop (w : WPv) (h last len : Nat) (known : List Nat := []) : X (Option Plan) := do
  -- registers for which the guess that they are a function of the index was wrong
  let noFun ← IO.mkRef known
  let lctx ← getLCtx
  let outer (e : Expr) (ok : Array Expr := #[]) : Bool := !e.hasMVar && !e.hasAnyFVar fun f => !lctx.contains f && !ok.contains (.fvar f)
  let goal (w : WPv) : X MVarId := return (← mkFreshExprSyntheticOpaqueMVar w.expr).mvarId!
  let saved ← Meta.saveState; let st ← get
  let probing (b : Bool) : X Unit := modify fun s => { s with probing := b, asked := {} }
  let cs := listElems w.C
  let act : X (Option Plan) := do
    -- 1. what changes
    probing true
    let plan ← IO.mkRef (none : Option Plan)
    let conds ← IO.mkRef 0
    let out ← probe h last len (← goal w) fun w' cs' => do
      conds.modify (· + cs'.size)
      let mut steps := (w.r.getAppArgs.zip w'.r.getAppArgs).map fun (a, b) => if a == b then some 0 else linConst? (wSub b a)
      let mut stores := #[]
      for (c, c') in cs.zip (listElems w'.C) do
        let some new := newStores c c' | throwError "stores"
        match new with
        | #[] => stores := stores.push none
        | #[(o, s, _)] =>
          unless outer o do throwError "place of a store"
          stores := stores.push (some { off := o, bytes := (byteAt.szOf s).getD 0, sz := s : Store })
        | _ => throwError "several stores to a segment"
      if let some p ← plan.get then
        steps := (steps.zip p.steps).map fun (a, b) => if a == b then a else none
        unless (stores.zip p.stores).all (fun (a, b) => a.map (·.off) == b.map (·.off) && a.map (·.bytes) == b.map (·.bytes)) do
          throwError "stores differ"
      plan.set (some { steps, stores, vals := stores.map fun _ => none, invs := #[] })
    let some p0 ← plan.get | return none
    let decided := out == 0 || (← conds.get) == 0
    let mut p := p0
    /- registers and stores of an arrival at the head against the plan -/
    let compare (p : Plan) (i : Expr) (w1 w' : WPv) : X (Array (Option Nat)) := do
      let mut steps := p.steps
      for (a, b, k) in (w1.r.getAppArgs.zip (w'.r.getAppArgs)).zipIdx.map (fun ((a, b), k) => (a, b, k)) do
        if let some d := p.steps[k]! then
          if a != b || d != 0 then
            unless linConst? (wSub b a) == some d do steps := steps.set! k none
        else if let some f := p.funs[k]?.join then
          let next ← sv (mkApp f (wAdd i (wordLit 1))).headBeta
          unless next.expr == (← sv b).expr do noFun.modify fun l => if l.contains k then l else k :: l
      for (s?, c1, c') in p.stores.zip ((listElems w1.C).zip (listElems w'.C)) do
        let some new := newStores c1 c' | throwError "stores"
        match s?, new with
        | none, #[] => pure ()
        | some s, #[(o, sz, _)] =>
          let (some a, some b) := (offWord? o, offWord? s.off) | throwError "place of a store"
          unless sz == s.sz && linConst? (wSub a (wAdd b (wMul (wordLit s.bytes) i))) == some 0 do throwError "stores are not next to each other"
        | _, _ => throwError "stores differ"
      return steps
    -- 2. conditions
    let cands ← IO.mkRef (#[] : Array Expr)
    for round in [0:6] do
      cands.set #[]
      let steps ← IO.mkRef p.steps
      let funs ← IO.mkRef (p.steps.map fun _ => (none : Option Expr))
      let seen ← IO.mkRef 0
      -- a condition on a register that turns out to be a function of the index gives a bound in the next round
      let data ← IO.mkRef (none : Option MessageData)
      let p1 := p
      let out ← p1.inside w false fun i _ _ w1 => do
        probe h last len (← goal w1) fun w' cs' => do
          let new ← compare p1 i w1 w'
          -- what the register holds at the end of iteration `i - 1`, if it holds that before the loop, too
          seen.modify (· + 1)
          for (x, k) in w'.r.getAppArgs.zipIdx do
            if p1.free k && !(← noFun.get).contains k && x.containsFVar i.fvarId! && outer x #[i] then
              let f ← mkLambdaFVars #[i] (← sv (x.replaceFVar i (wSub i (wordLit 1)))).expr
              if (← sv (mkApp f (wordLit 0)).headBeta).expr == w.r.getAppArgs[k]! then funs.modify (·.set! k (some f))
          steps.modify fun s => (s.zip new).map fun (a, b) => if a == b then a else none
          for c in cs' do
            unless c.containsFVar i.fvarId! do
              unless outer c do data.set (some m!"a condition on data: {c}")
              continue
            let some bs ← boundsFrom c i | throwError "a condition that gives no bound: {c}"
            for b in bs do
              if outer b #[i] then
                let b ← mkLambdaFVars #[i] b
                unless (← cands.get).contains b do cands.modify (·.push b)
      if out == 0 then return none
      let wrong ← noFun.get
      if (List.range p1.funs.size).any fun k => (p1.funs[k]!).isSome && wrong.contains k then
        p := { p1 with funs := p1.funs.mapIdx fun k f => if wrong.contains k then none else f }
        continue
      let fs ← if (← seen.get) == 1 then funs.get else pure (p.steps.map fun _ => none)
      if (← steps.get) == p.steps && (p1.funs.any (·.isSome) || fs.all (·.isNone)) then
        if let some m ← data.get then throwError m
      if (← steps.get) == p.steps && (p1.funs.any (·.isSome) || fs.all (·.isNone)) then break
      if round ≥ 4 then throwError "registers"
      p := { p with steps := ← steps.get, funs := if (← steps.get) == p.steps then fs else #[] }
    -- a loop whose number of iterations is a literal is unrolled
    if decided && (← cands.get).all (!·.hasFVar) && !(st.summ && (← cands.get).any longCount) then return none
    probing false
    let mut invs := #[]
    for b in ← cands.get do
      let ((some _), _) ← (omegaProve (mkApp b (wordLit 0)).headBeta).run #[] |
        cmLog fun _ => return s!"loop {h}: not true at the start: {← ppExpr b}"
        continue
      invs := invs.push b
    -- 3. invariants and values
    for _ in [0:invs.size + 1] do
      let p1 := { p with invs }
      let bad ← IO.mkRef (#[] : Array Expr)
      let vals ← IO.mkRef (none : Option (Array (Option Expr)))
      discard <| p1.inside w false fun i _ _ w1 => do
        withLocalDeclsDND (invs.map fun b => (`hinv, (mkApp b i).headBeta)) fun _ => do
          probe h last len (← goal w1) fun w' _ => do
            for b in invs do
              if let (none, _) ← (omegaProve (mkApp b (wAdd i (wordLit 1))).headBeta).run #[] then
                unless (← bad.get).contains b do bad.modify (·.push b)
            unless (← bad.get).isEmpty do return
            if let (none, _) ← (omegaProve (noWrap i)).run #[] then throwError "the index may wrap"
            unless (← compare p1 i w1 w') == p1.steps do throwError "registers"
            let wrong ← noFun.get
            unless (List.range p1.funs.size).all fun k => (p1.funs[k]!).isNone || !wrong.contains k do throwError "a register is no function of the index"
            for (x, k) in w'.r.getAppArgs.zipIdx do
              if p1.free k then unless outer x #[i] do throwError "a register depends on its value before"
            let mut vs := #[]
            for (c1, c') in (listElems w1.C).zip (listElems w'.C) do
              match newStores c1 c' with
              | some #[(_, _, v)] =>
                unless outer v #[i] do throwError "a stored value depends on earlier iterations"
                vs := vs.push (some (← mkLambdaFVars #[i] v))
              | _ => vs := vs.push none
            if let some old ← vals.get then unless old == vs do throwError "values differ"
            vals.set (some vs)
      let b ← bad.get
      if b.isEmpty then
        let some vs ← vals.get | throwError "no way back"
        return some { p1 with vals := vs }
      cmLog fun _ => return s!"loop {h}: not kept: {← b.mapM fun e => return toString (← ppExpr e)}"
      invs := invs.filter (!b.contains ·)
    throwError "invariants"
  let r ← tryCatchRuntimeEx (do let r ← act; return Except.ok r) fun ex => return .error (← ex.toMessageData.toString)
  -- the trial may only wait for a case split that the run makes at its next step: ask again after it
  let split := (← get).want matches some (.cond _)
  let wrong ← noFun.get
  saved.restore; set { st with retry := split }
  -- once more without the guesses that were wrong
  if (r matches .error _) && wrong.length > known.length then return ← planLoop w h last len wrong
  match r with
  | .ok p =>
    if let some p := p then
      cmLog fun _ => return s!"loop {h}: steps {p.steps} invariants {← p.invs.mapM fun e => return toString (← ppExpr e)}"
    return p
  | .error m => unless split do modify fun s => { s with hopeless := h :: s.hopeless }
                cmLog fun _ => return s!"loop {h}: no summary: {m}"
                return none

/-- `Same` for contents that agree one by one, `hs` proves `∀ j, a.get j = b.get j`. -/
def sameList (as bs hs : List Expr) : MetaM Expr := do
  let nil ← mkListLit (mkConst ``Mm) []
  let mut p := mkConst ``True.intro; let mut A := nil; let mut B := nil
  for (a, b, h) in (as.zip (bs.zip hs)).reverse do
    let t := .forallE `j (mkConst ``Nat) (mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) (mkApp2 (mkConst ``Mm.get) a (.bvar 0)) (mkApp2 (mkConst ``Mm.get) b (.bvar 0))) .default
    p := mkApp4 (mkConst ``And.intro) t (mkApp2 (mkConst ``Same) A B) h p
    A ← mkAppM ``List.cons #[a, A]; B ← mkAppM ``List.cons #[b, B]
  return p
def sameRefl (a : Expr) : Expr :=
  .lam `j (mkConst ``Nat) (mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) (mkApp2 (mkConst ``Mm.get) a (.bvar 0))) .default

/-- Equal words, by linear arithmetic or after simplification. -/
def wordEq (a b : Expr) : Y Expr := do
  if a == b then return ← mkEqRefl a
  if let some h ← linEq? a b then return h
  let ra ← sv a; let rb ← sv b
  if ra.expr == rb.expr then return ← mkEqTrans (← ra.getProof) (← mkEqSymm (← rb.getProof))
  let some h ← omegaProve (natEq (wordNat a) (wordNat b)) | throwError "not equal: {a} and {b}"
  mkAppM ``BitVec.eq_of_toNat_eq #[h]

def regsEq (r r' : Expr) : Y Expr := do
  let a := r.getAppArgs; let b := r'.getAppArgs
  let hs ← (a.zip b).mapM fun (x, y) => wordEq x y
  return mkAppN (mkConst ``regs_congr) (a ++ b ++ hs)

def convE (w : WPv) (r' C' hr hC h : Expr) : MetaM Expr :=
  mkNamed ``WP.conv [(`E, w.E), (`G, w.G), (`r, w.r), (`r', r'), (`pc, w.pc), (`f, w.f), (`it, w.it), (`C, w.C), (`C', C'), (`Q, w.Q), (`hr, hr), (`hC, hC), (`h, h)]

/-- Summarise the loop at the head of which the goal is, if there is one. The new goal is any iteration of it. -/
def startLoop (g : MVarId) (w : WPv) (h : Nat) : X (Option MVarId) := g.withContext do
  let some it ← getBitVecValue? w.it | return none
  unless w.r.isAppOfArity ``regs 16 && it.2.toNat == 0 do return none
  let some (last, len) ← lastBranch? h | return none
  if (← get).unroll.contains (h, last) || (← get).hopeless.count h ≥ 4 then return none
  let t0 ← IO.monoMsNow
  loopStat.modify fun s => { s with trials := s.trials + 1 }
  let p? ← planLoop w h last len
  let t1 ← IO.monoMsNow
  cmLog fun _ => return s!"plan {h} {last} {t1 - t0} ms"
  let some p := p? | do
    -- after a failure that is none, the loop is asked again at its next iteration or after the split
    let n := (← get).retries.getD h 0
    if (← get).retry then modify fun s => { s with retries := s.retries.insert h (n + 1) }
    if !(← get).retry || n ≥ 4 then modify fun s => { s with unroll := (h, last) :: s.unroll }
    modify fun s => { s with retry := false }
    return none
  let cs := listElems w.C
  let act : Y MVarId := do
    let S ← p.inside w true fun i fl ts w1 => do
      let mut b := w1.expr
      for v in p.invs.reverse do b ← mkArrow (mkApp v i).headBeta b
      mkLambdaFVars #[i] (← mkForallFVars (#[fl] ++ ts) b)
    let at_ (i : Expr) := (mkApp S i).headBeta
    let stepTy ← withLocalDeclD `i wordTy fun i => do
      let ih := mkApp3 (mkConst ``Again) (mkNatLit h) (mkNatLit last) (← mkArrow (noWrap i) (at_ (wAdd i (wordLit 1))))
      mkForallFVars #[i] (.forallE `again ih (at_ i) .default)
    let m ← mkFreshExprSyntheticOpaqueMVar stepTy
    let z := wordLit 0
    let rs := w.r.getAppArgs
    let any := rs.zipIdx.filterMap fun (x, k) => if p.free k then some x else none
    let hs ← p.invs.mapM fun b => do
      let some h ← omegaProve (mkApp b z).headBeta | throwError "invariant at the start"
      return h
    let pf := mkAppN (mkApp2 (mkConst ``count_up) S m) (#[w.f] ++ any ++ hs)
    let gs := p.stores.mapIdx fun k s? => match s?, p.vals[k]! with
      | some s, some v => genE s v
      | _, _ => z
    let w0 ← p.state w z any gs
    let mut same := []
    for (c, k) in cs.zipIdx do
      same := (match p.stores[k]! with
        | none => sameRefl c
        | some s => mkAppN (mkConst ``fill_zero) #[s.off, natMul s.bytes (wordNat z), gs[k]!, mkApp (mkConst ``Mm.get) c,
            mkExpectedPropHint (rfl' (mkConst ``Nat) (mkNatLit 0)) (natEq (natMul s.bytes (wordNat z)) (mkNatLit 0))]) :: same
    -- the state after 0 iterations as `S` states it: sums are not in normal form there
    let some w0' := wp? (← instantiateForall' (at_ z) (#[w.f] ++ any) p.invs.size) | throwError "state"
    let _ := w0
    let hC ← sameList cs.toList (listElems w0'.C).toList same.reverse
    g.assign (← convE w w0'.r w0'.C (← regsEq w.r w0'.r) hC pf)
    return m.mvarId!
  let (m, _) ← act.run #[]
  let mut names := [`i, `again, `fl] ++ p.names.toList ++ p.invs.toList.map fun _ => `hinv
  let (_, g) ← m.introN names.length names
  loopStat.modify fun s => { s with used := h :: s.used }
  return some g
where
  instantiateForall' (e : Expr) (xs : Array Expr) (n : Nat) : MetaM Expr := do
    let mut e ← instantiateForall e xs
    for _ in [0:n] do e := e.bindingBody!
    return e

/-- In the run without summaries: this path is at the head of a loop again after a condition in it was open, so the number of iterations is
not known. Whether the loop has a summary and may take more than `unrollLimit` iterations, alone or together with those before it. If not, the run goes on as before. -/
def summaryDue (g : MVarId) (w : WPv) (h : Nat) : X Bool := g.withContext do
  let some b := (← get).due | return false
  let some (last, len) ← lastBranch? h | return false
  unless h ≤ b && b ≤ last && w.r.isAppOfArity ``regs 16 do return false
  modify fun s => { s with due := none }
  let n := (← asked.get).getD b 0
  if n ≥ 4 then return false
  asked.modify (·.insert b (n + 1))
  loopStat.modify fun s => { s with trials := s.trials + 1 }
  let some p ← planLoop w h last len | return false
  let before := ((← get).passed.filter (·.1 != b)).foldl (fun k x => k * x.2) 1
  for v in p.invs do
    let (``LE.le, #[_, _, _, m]) := (mkApp v (wordLit 0)).headBeta.getAppFnArgs | continue
    let mut k := unrollLimit
    unless (← (omegaProve (leE m (mkNatLit k))).run #[]).1.isSome do continue
    -- a closer bound, by halves
    while k > 1 do
      unless (← (omegaProve (leE m (mkNatLit (k / 2)))).run #[]).1.isSome do break
      k := k / 2
    if before * k > unrollLimit then return true
    modify fun s => { s with passed := (b, k) :: s.passed.filter (·.1 != b) }
    return false
  return true

/-- One store on top of the filled part `fill off (s * i) (gen s v) f0`: the filled part of the next iteration, with the proof. -/
def grow? (c i : Expr) : Y (Option (Expr × Expr)) := do
  let (``Mm.wr, #[o, sz, x, c']) := c.getAppFnArgs | return none
  let (``Mm.base, #[f]) := c'.getAppFnArgs | return none
  let (``fill, #[off, n, g, f0]) := f.getAppFnArgs | return none
  let (``gen, #[sE, v]) := g.getAppFnArgs | return none
  let some s := natLit? sE | return none
  unless n == natMul s (wordNat i) && byteAt.szOf sz == some s do return none
  let some ho ← omegaProve (natEq o (natAdd off (natMul s (wordNat i)))) | return none
  let some hi ← omegaProve (noWrap i) | return none
  let hv ← wordEq x (mkApp v i).headBeta
  let new := mkApp (mkConst ``Mm.base) (mkApp4 (mkConst ``fill) off (natMul s (wordNat (wAdd i (wordLit 1)))) g f0)
  return some (new, mkAppN (mkConst ``fill_store) #[off, sE, o, i, x, sz, v, f0, ← mkEqRefl sE, hv, ho, hi])

/-- The index in the hypothesis of a loop. -/
def indexOf (ih : Expr) : MetaM Expr := do
  let .forallE _ hw _ _ := ih.appArg! | throwError "loop"
  let some x := hw.appFn!.appArg!.appFn!.appArg! |> some | throwError "loop"
  return x.appArg!

/-- The goal is at the head again: it follows from the hypothesis of the loop. -/
def closeLoop (g : MVarId) (w : WPv) (ih : LocalDecl) : X Unit := g.withContext do
  let ty ← instantiateMVars ih.type
  let i ← indexOf ty
  let act : Y Unit := do
    let rs := w.r.getAppArgs
    let mut e := ty.appArg!
    let mut pf := ih.toExpr
    repeat
      let .forallE n d b _ := e | break
      let x ← match n with
        | `fl => pure w.f
        | .str .anonymous s =>
          if let some k := if s.startsWith "t" then (s.drop 1).toNat? else none then pure rs[k]!
          else prove d
        | _ => prove d
      pf := mkApp pf x; e := b.instantiate1 x
    let some w' := wp? e | throwError "loop"
    let mut same := []
    for (c, c') in (listElems w.C).zip (listElems w'.C) do
      if c == c' then same := sameRefl c :: same else
        let some (new, h) ← grow? c i | throwError "the contents after an iteration: {c}"
        unless new == c' do throwError "the contents after an iteration: {new}, not {c'}"
        same := h :: same
    g.assign (← convE w w'.r w'.C (← regsEq w.r w'.r) (← sameList (listElems w.C).toList (listElems w'.C).toList same.reverse) pf)
  discard <| act.run #[]
where
  prove (d : Expr) : Y Expr := do
    let some h ← omegaProve d | throwError "not shown for the next iteration: {d}"
    return h

/-- The run has left the loop: stores of the last iteration join the filled part, and the index is what the facts say it is. The new
goal, and the equation for the index. -/
def leaveLoop (g : MVarId) (w : WPv) (ih : LocalDecl) : X (MVarId × Option FVarId) := g.withContext do
  let i ← indexOf (← instantiateMVars ih.type)
  let mut g := g
  let act : Y (Option (Expr × Expr)) := do
    let mut same := []; let mut cs := []; let mut new := false
    for c in listElems w.C do
      match ← grow? c i with
      | some (c', h) => cs := c' :: cs; same := h :: same; new := true
      | none => cs := c :: cs; same := sameRefl c :: same
    unless new do return none
    return some (← mkListLit (mkConst ``Mm) cs.reverse, ← sameList (listElems w.C).toList cs.reverse same.reverse)
  if let (some (C', hC), _) ← act.run #[] then
    let m ← mkFreshExprSyntheticOpaqueMVar { w with C := C' }.expr
    g.assign (← convE w w.r C' (← mkEqRefl w.r) hC m)
    g := m.mvarId!
  -- the index at the end
  let mut eq? : Option (Expr × Expr) := none
  let mut invs := #[]
  if i.isFVar then
    for d in ← getLCtx do
      if d.isImplementationDetail || d.userName.eraseMacroScopes != `hinv then continue
      let ty ← instantiateMVars d.type
      unless ty.containsFVar i.fvarId! do continue
      invs := invs.push d.fvarId
      if eq?.isSome then continue
      let a := ty.appFn!.appArg!; let b := ty.appArg!
      unless a.isAppOfArity ``BitVec.toNat 2 && b.isAppOfArity ``BitVec.toNat 2 do continue
      for k in if ty.isAppOf ``LT.lt then [1, 0] else [0] do
        let some T := solveFor? (wSub (wAdd a.appArg! (wordLit k)) b.appArg!) i | continue
        if let (some h, _) ← (omegaProve (natEq (wordNat i) (wordNat T))).run #[] then
          eq? := some (← mkEq i T, ← mkAppM ``BitVec.eq_of_toNat_eq #[h]); break
  g ← g.tryClear ih.fvarId
  let some (e, h) := eq? | return (g, none)
  for f in invs.reverse do g ← g.tryClear f
  let (f, g') ← (← g.assert `hend e h).intro1P
  return (g', some f)

end CortexM.Prove
