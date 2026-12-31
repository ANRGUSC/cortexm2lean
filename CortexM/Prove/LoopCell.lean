import CortexM.Prove.LoopTac
import CortexM.Prove.Cells
/-!
Loops that keep their counter in memory, a second shape for the rule of `LoopTac.lean`, tried only where that one finds no plan.

Every iteration stores once to the same literal place of a segment, a byte or a word, and what it stores is linear in the index. The state at the head is
the contents before the loop with one such store on top (`Cells.lean`). The plan is guessed from three trial runs of one iteration:
1. from the state before the loop, and 2. from the state after that: what each place and each register gains per iteration;
3. from the state after `i` iterations: the conditions to stay in the loop. `t ≠ y`, where the low bits of `t` are linear in `i`, suggests a
bound on `i`.
The run before the rule, `startCell` and `closeCell` prove what the plan claims, with `count_up`: that the place holds the value for 0
iterations before the loop, that an iteration leads from the value for `i` to that for `i + 1`, that the bound is kept, and that `i + 1`
doesn't wrap. So a counter that misses its end, for example because it is stepped by 2, has no summary: its bound is not kept.
-/
namespace CortexM.Prove
open Lean Meta Elab Tactic CortexM.Machine

/-- A place that every iteration stores to. -/
structure Cell where
  seg : Nat
  off : Nat
  sz : Expr
  bytes : Nat
  /-- the value for 0 iterations, and what an iteration adds -/
  start : Expr
  step : Nat

structure CellPlan where
  /-- growth of the registers; `none`: anything -/
  steps : Array (Option Nat)
  cells : Array Cell
  /-- what holds at the head after `i` iterations, as functions -/
  invs : Array Expr := #[]

def Cell.val (c : Cell) (i : Expr) : Expr := linExpr (wAdd c.start (wMul (wordLit c.step) i))

/-- The registers as a plan of `LoopTac.lean` that knows no stores: these are part of the state that it is given. -/
def CellPlan.regs (p : CellPlan) (segs : Nat) : Plan :=
  { steps := p.steps, stores := Array.replicate segs none, vals := Array.replicate segs none, invs := p.invs }

def CellPlan.state (p : CellPlan) (w : WPv) (i : Expr) : MetaM WPv := do
  let mut cs := listElems w.C
  for c in p.cells do cs := cs.set! c.seg (mkApp4 (mkConst ``Mm.wr) (mkNatLit c.off) c.sz (c.val i) cs[c.seg]!)
  return { w with C := ← mkListLit (mkConst ``Mm) cs.toList }

/-- Work in the context of iteration `i`. -/
def CellPlan.inside {α} [Inhabited α] (p : CellPlan) (w : WPv) (k : Expr → Expr → Array Expr → WPv → X α) : X α := do
  let q := p.regs (listElems w.C).size
  withLocalDeclD `i wordTy fun i => withLocalDeclD `fl (mkConst ``Flags) fun fl =>
    withLocalDeclsD (q.names.map fun n => (n, fun _ => pure wordTy)) fun ts => do
      k i fl ts { (← q.state (← p.state w i) i ts #[]) with f := fl }

/-- The last store to each place among those on top of `c0`: offset, size and value. `none`: a place that is not literal, or two places that
overlap. -/
def cellStores (c0 c : Expr) : Option (Array (Nat × Expr × Expr)) := do
  let mut out := #[]
  for (o, s, v) in ← newStores c0 c do
    let o ← natLit? o
    let n ← byteAt.szOf s
    if out.any fun (o', s', _) => o' == o && s' == s then failure  -- more than one store per iteration
    guard (out.all fun (o', s', _) => o + n ≤ o' || o' + (byteAt.szOf s').getD 0 ≤ o)
    out := out.push (o, s, v)
  return out

/-- Words that have the low bits of `e`, for a guess: extensions and cuts are left out. -/
partial def uncut (e : Expr) : Expr :=
  match e.consumeMData.getAppFnArgs with
  | (``BitVec.setWidth, #[_, _, x]) => uncut x
  | (``BitVec.extractLsb', #[_, s, _, x]) => if natLit? s == some 0 then uncut x else e
  | (f, #[a, b, c, d, x, y]) =>
    if f == ``HAdd.hAdd || f == ``HSub.hSub then mkAppN e.consumeMData.getAppFn #[a, b, c, d, uncut x, uncut y] else e
  | _ => e

/-- Bounds on `i` from the condition `¬ a = b` to stay in the loop. -/
def cellBounds (P i : Expr) : MetaM (Array Expr) := do
  let some p := P.not? | return #[]
  let some (_, a, b) := p.eq? | return #[]
  let (t, y) := if a.containsFVar i.fvarId! then (a, b) else (b, a)
  if y.containsFVar i.fvarId! then return #[]
  let some n ← widthOf? y | return #[]
  let y := if n == 32 then y else mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit n) (mkNatLit 32) y
  let t := uncut t
  unless (← widthOf? t) == some 32 do return #[]
  let some T := solveFor? (wSub t y) i | return #[]
  return #[leE (wordNat i) (wordNat T)]

/-- Find a plan by trial runs. The state is as before afterwards. -/
def planCell (w : WPv) (h last len : Nat) : X (Option CellPlan) := do
  let lctx ← getLCtx
  let outer (e : Expr) (ok : Array Expr := #[]) : Bool := !e.hasMVar && !e.hasAnyFVar fun f => !lctx.contains f && !ok.contains (.fvar f)
  let goal (w : WPv) : X MVarId := return (← mkFreshExprSyntheticOpaqueMVar w.expr).mvarId!
  let saved ← Meta.saveState; let st ← get
  let probing (b : Bool) : X Unit := modify fun s => { s with probing := b, asked := {} }
  /- the one state in which an iteration arrives at the head again -/
  let once (w : WPv) : X WPv := do
    let r ← IO.mkRef (none : Option WPv)
    discard <| probe h last len (← goal w) fun w' cs => do
      -- a way that the facts rule out is none
      if let some _ := (← (omegaProve (mkConst ``False)).run #[]).1 then return
      cmLog fun _ => return s!"loop {h}: a way through: {← cs.mapM fun e => return toString (← ppExpr e)}, contents {← ppExpr w'.C}"
      if (← r.get).isSome then throwError "several ways through an iteration"
      r.set (some w')
    let some w' ← r.get | throwError "no way back"
    return w'
  let act : X CellPlan := do
    probing true
    -- 1. and 2. what changes
    let w1 ← once w
    let w2 ← once w1
    let (r0, r1, r2) := (w.r.getAppArgs, w1.r.getAppArgs, w2.r.getAppArgs)
    let steps := (r0.zip (r1.zip r2)).map fun (a, b, c) => do
      let d ← if a == b then some 0 else linConst? (wSub b a)
      let d' ← if b == c then some 0 else linConst? (wSub c b)
      guard (d == d'); return d
    let mut cells := #[]
    for (c0, c1, c2) in (listElems w.C).zip ((listElems w1.C).zip (listElems w2.C)) do
      cells := cells.push (cellStores c0 c1, cellStores c1 c2)
    let mut out := #[]
    for (x, seg) in cells.zipIdx do
      let (some a, some b) := x | throwError "stores"
      unless a.size == b.size do throwError "stores differ"
      if a.size > 1 then throwError "several stores to a segment"
      for (o, s, v1) in a do
        let some (_, _, v2) := b.find? fun (o', s', _) => o' == o && s' == s | throwError "stores differ"
        let some d := linConst? (wSub (uncut v2) (uncut v1)) | throwError "a stored value that is not linear"
        unless s.isConstOf ``Size.b || s.isConstOf ``Size.w do throwError "size of a store"
        let start := linExpr (wSub (uncut v1) (wordLit d))
        unless outer start do throwError "a stored value"
        out := out.push { seg, off := o, sz := s, bytes := (byteAt.szOf s).getD 0, start, step := d : Cell }
    if out.isEmpty then throwError "no store"
    let p : CellPlan := { steps, cells := out }
    -- 3. the conditions
    let cands ← IO.mkRef (#[] : Array Expr)
    let ways ← p.inside w fun i _ _ w1 => do
      probe h last len (← goal w1) fun _ cs => do
        for c in cs do
          if c.containsFVar i.fvarId! then
            for b in ← cellBounds c i do
              if outer b #[i] then
                let b ← mkLambdaFVars #[i] b
                unless (← cands.get).contains b do cands.modify (·.push b)
    if ways == 0 then throwError "no way out"
    probing false
    let mut invs := #[]
    for b in ← cands.get do
      if let (some _, _) ← (omegaProve (mkApp b (wordLit 0)).headBeta).run #[] then invs := invs.push b
    if invs.isEmpty then throwError "no bound"
    let p := { p with invs }
    -- the same run with the bound: all that `closeCell` will have to prove
    discard <| p.inside w fun i _ _ w1 => do
      withLocalDeclsDND (invs.map fun b => (`hinv, (mkApp b i).headBeta)) fun _ => do
        probe h last len (← goal w1) fun w' _ => do
          let need (q : Expr) (what : String) : X Unit := do
            if let (none, _) ← (omegaProve q).run #[] then throwError "{what}: {q}"
          for b in invs do need (mkApp b (wAdd i (wordLit 1))).headBeta "a bound that is not kept"
          need (noWrap i) "the index may wrap"
          for (x, k) in w'.r.getAppArgs.zipIdx do
            match p.steps[k]! with
            | some d =>
              -- also a register that is the count only after a cut to its low bits, which the bound makes harmless
              let y := wAdd w1.r.getAppArgs[k]! (wordLit d)
              unless linConst? (wSub x y) == some 0 do need (natEq (wordNat x) (wordNat y)) "registers"
            | none => unless outer x #[i] do throwError "a register depends on its value before"
          for (c, c') in (listElems w1.C).zip (listElems w'.C) do
            unless (cellStores c c').isSome do throwError "stores"
    return p
  let r ← tryCatchRuntimeEx (do let r ← act; return Except.ok r) fun ex => return .error (← ex.toMessageData.toString)
  saved.restore; set st
  match r with
  | .ok p =>
    cmLog fun _ => return s!"loop {h}: counter in memory, steps {p.steps}, places {p.cells.map (·.off)}, bounds {← p.invs.mapM fun e => return toString (← ppExpr e)}"
    return some p
  | .error m => cmLog fun _ => return s!"loop {h}: no summary with a counter in memory: {m}"; return none

/-- Equal bytes, after simplification or by linear arithmetic. -/
def byteEq (a b : Expr) : Y Expr := do
  let ra ← sv a; let rb ← sv b
  if ra.expr == rb.expr then return ← mkEqTrans (← ra.getProof) (← mkEqSymm (← rb.getProof))
  let n (x : Expr) := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 8) x
  let some h ← omegaProve (natEq (n a) (n b)) | throwError "not equal: {a} and {b}"
  mkAppM ``BitVec.eq_of_toNat_eq #[h]

/-- `∀ j, m.get j = (wr c.off c.sz x m).get j`: the place holds `x` already. -/
def cellHolds (c : Cell) (m x : Expr) : Y Expr := do
  let hs ← (List.range c.bytes).mapM fun k => do
    let get := mkApp2 (mkConst ``Mm.get) m (mkNatLit (c.off + k))
    -- the values in the stores are variables for the evaluation: with unknown words in them the kernel would not come to an end
    let (v, h) ← absEq (valuesOf (mkConst ``Unit) (mkConst ``Unit) (← mkListLit (mkConst ``Mm) [m])) get fun sub _ => do
      let some v ← byteAt (sub m) (c.off + k) | throwError "byte {c.off + k}"
      return (v, ← mkEqRefl v)
    let want := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit 32) (mkNatLit (8 * k)) (mkNatLit 8) x
    mkEqTrans h (← byteEq v want)
  let f := if c.bytes == 1 then ``cell_start_b else ``cell_start_w
  return mkAppN (mkConst f) (#[m, mkNatLit c.off, x] ++ hs.toArray)

/-- Chain of `∀ j, a.get j = b.get j`. -/
def getTrans (h1 h2 : Expr) : MetaM Expr :=
  withLocalDeclD `j (mkConst ``Nat) fun j => do mkLambdaFVars #[j] (← mkEqTrans (mkApp h1 j) (mkApp h2 j))

/-- Summarise a loop with its counter in memory, at the head of which the goal is. -/
def startCell (g : MVarId) (w : WPv) (h : Nat) : X (Option MVarId) := g.withContext do
  let some it ← getBitVecValue? w.it | return none
  unless w.r.isAppOfArity ``CortexM.Prove.regs 16 && it.2.toNat == 0 do return none
  let some (last, len) ← lastBranch? h | return none
  loopStat.modify fun s => { s with trials := s.trials + 1 }
  let some p ← planCell w h last len | return none
  let q := p.regs (listElems w.C).size
  let act : Y MVarId := do
    let S ← p.inside w fun i fl ts w1 => do
      let mut b := w1.expr
      for v in p.invs.reverse do b ← mkArrow (mkApp v i).headBeta b
      mkLambdaFVars #[i] (← mkForallFVars (#[fl] ++ ts) b)
    let at_ (i : Expr) := (mkApp S i).headBeta
    let stepTy ← withLocalDeclD `i wordTy fun i => do
      let ih := mkApp3 (mkConst ``Again) (mkNatLit h) (mkNatLit last) (← mkArrow (noWrap i) (at_ (wAdd i (wordLit 1))))
      mkForallFVars #[i] (.forallE `again ih (at_ i) .default)
    let m ← mkFreshExprSyntheticOpaqueMVar stepTy
    let z := wordLit 0
    let any := w.r.getAppArgs.zipIdx.filterMap fun (x, k) => if q.free k then some x else none
    let hs ← p.invs.mapM fun b => do
      let some h ← omegaProve (mkApp b z).headBeta | throwError "bound at the start"
      return h
    let pf := mkAppN (mkApp2 (mkConst ``count_up) S m) (#[w.f] ++ any ++ hs)
    let some w0 := wp? (← startLoop.instantiateForall' (at_ z) (#[w.f] ++ any) p.invs.size) | throwError "state"
    let mut same := []
    for (c, c') in (listElems w.C).zip (listElems w0.C) do
      -- the stores on top of `c`, the lowest first
      let some new := newStores c c' | throwError "state"
      let mut cur := c; let mut pr := sameRefl c
      for (o, s, v) in new.reverse do
        let some o' := natLit? o | throwError "state"
        let cell : Cell := { seg := 0, off := o', sz := s, bytes := (byteAt.szOf s).getD 0, start := v, step := 0 }
        pr ← getTrans pr (← cellHolds cell cur v)
        cur := mkApp4 (mkConst ``Mm.wr) o s v cur
      same := pr :: same
    let hC ← sameList (listElems w.C).toList (listElems w0.C).toList same.reverse
    g.assign (← convE w w0.r w0.C (← regsEq w.r w0.r) hC pf)
    return m.mvarId!
  let (m, _) ← act.run #[]
  let names := [`i, `againCell, `fl] ++ q.names.toList ++ p.invs.toList.map fun _ => `hinv
  let (_, g) ← m.introN names.length names
  loopStat.modify fun s => { s with used := h :: s.used }
  return some g

/-- `c` has one store more to each place than the state `c'` of the next iteration: `∀ j, c.get j = c'.get j`. -/
def cellNext (c c' : Expr) : Y Expr := do
  -- as for unknown contents: byte by byte at the places, and below them the same term
  let rec top (e : Expr) (acc : Array (Expr × Expr × Expr)) : Array (Expr × Expr × Expr) × Expr :=
    match e with
    | .app (.app (.app (.app (.const ``Mm.wr _) o) s) v) m => top m (acc.push (o, s, v))
    | _ => (acc, e)
  let (new, _) := top c' #[]
  let some (o, s, z) := new[0]? | throwError "state"
  let (``Mm.wr, #[o1, s1, y, m1]) := c.getAppFnArgs | throwError "no store in this iteration"
  let (``Mm.wr, #[o2, s2, x, m]) := m1.getAppFnArgs | throwError "no store before"
  unless o1 == o && s1 == s && o2 == o && s2 == s do throwError "stores differ"
  unless c' == mkApp4 (mkConst ``Mm.wr) o s z m do throwError "the contents after an iteration"
  return mkAppN (mkConst ``cell_store) #[m, o, s, x, y, z, ← wordEq y z]

/-- The goal is at the head again: it follows from the hypothesis of the loop. -/
def closeCell (g : MVarId) (w : WPv) (ih : LocalDecl) : X Unit := g.withContext do
  let act : Y Unit := do
    let mut e := (← instantiateMVars ih.type).appArg!
    let mut pf := ih.toExpr
    repeat
      let .forallE n d b _ := e | break
      let x ← match n with
        | `fl => pure w.f
        | .str .anonymous s =>
          if let some k := if s.startsWith "t" then (s.drop 1).toNat? else none then pure w.r.getAppArgs[k]!
          else closeLoop.prove d
        | _ => closeLoop.prove d
      pf := mkApp pf x; e := b.instantiate1 x
    let some w' := wp? e | throwError "loop"
    let mut same := []
    for (c, c') in (listElems w.C).zip (listElems w'.C) do
      same := (← if c == c' then pure (sameRefl c) else cellNext c c') :: same
    g.assign (← convE w w'.r w'.C (← regsEq w.r w'.r) (← sameList (listElems w.C).toList (listElems w'.C).toList same.reverse) pf)
  discard <| act.run #[]

/-! ### The two shapes in order -/

/-- Trial runs of this shape for a branch, in the run without summaries. -/
initialize askedCell : IO.Ref (Std.HashMap Nat Nat) ← IO.mkRef {}

/-- The run with summaries was started for a counter in memory. -/
initialize cellRun : IO.Ref Bool ← IO.mkRef false

/-- Whether a bound of a plan is at most `unrollLimit`. -/
def fewRounds (invs : Array Expr) : X Bool := do
  for v in invs do
    let (``LE.le, #[_, _, _, m]) := (mkApp v (wordLit 0)).headBeta.getAppFnArgs | continue
    if let (some _, _) ← (omegaProve (leE m (mkNatLit unrollLimit))).run #[] then return true
  return false

/-- In a run that was started for a counter in memory, the other loops go as in the run before: one with few iterations is unrolled. Its
summary would only bring an unknown count into the goals. -/
def unrolled (g : MVarId) (w : WPv) (h : Nat) : X Bool := g.withContext do
  unless ← cellRun.get do return false
  let some it ← getBitVecValue? w.it | return false
  unless w.r.isAppOfArity ``CortexM.Prove.regs 16 && it.2.toNat == 0 do return false
  let some (last, len) ← lastBranch? h | return false
  let some p ← planLoop w h last len | return false
  unless ← fewRounds p.invs do return false
  modify fun s => { s with unroll := (h, last) :: s.unroll, retry := false }
  return true

/-- `startLoop`, and only where it finds no plan for good, a counter in memory. -/
def startAny (g : MVarId) (w : WPv) (h : Nat) : X (Option MVarId) := do
  let marked := return (← get).unroll.any (·.1 == h) || (← get).hopeless.contains h
  let before : Bool ← marked
  if !before then if ← unrolled g w h then return none
  if let some g ← startLoop g w h then return some g
  if before || !(← marked) then return none
  startCell g w h

/-- `closeLoop`, for the shape that the loop was summarised with. -/
def closeAny (g : MVarId) (w : WPv) (ih : LocalDecl) : X Unit :=
  if ih.userName.eraseMacroScopes == `againCell then closeCell g w ih else closeLoop g w ih

/-- `summaryDue`, or the same for a counter in memory. -/
def summaryDueAny (g : MVarId) (w : WPv) (h : Nat) : X Bool := g.withContext do
  let b? := (← get).due
  if ← summaryDue g w h then return true
  let some b := b? | return false
  let some (last, len) ← lastBranch? h | return false
  unless h ≤ b && b ≤ last && w.r.isAppOfArity ``CortexM.Prove.regs 16 do return false
  let n := (← askedCell.get).getD b 0
  if n ≥ 2 then return false
  askedCell.modify (·.insert b (n + 1))
  loopStat.modify fun s => { s with trials := s.trials + 1 }
  let some p ← planCell w h last len | return false
  if ← fewRounds p.invs then return false
  cellRun.set true
  return true

end CortexM.Prove
