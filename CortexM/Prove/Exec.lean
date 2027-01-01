import CortexM.Prove.Wire
import CortexM.Prove.Start
import Std.Data.HashMap
/-!
The symbolic executor: a tactic that applies the rule of each instruction, keeps values in normal
form, decides conditions with the facts in the context and splits the goal where it can't.
Nothing here is trusted. Every step builds a proof that the kernel checks.
-/
namespace CortexM.Prove
open Lean Meta Elab Tactic CortexM.Machine

deriving instance ToExpr for Size
deriving instance ToExpr for Cond
deriving instance ToExpr for Sh
deriving instance ToExpr for Opnd
deriving instance ToExpr for Alu
deriving instance ToExpr for Addr
deriving instance ToExpr for Un
deriving instance ToExpr for Instr

/-- What the proof did about loops, for its last message. -/
structure LoopStat where
  /-- heads at which a summary was used -/
  used : List Nat := []
  trials : Nat := 0
  /-- a loop that has a summary was unrolled -/
  unrolled : Bool := false
  /-- the run was stopped at a loop that is too long to unroll (`summaryDue`) -/
  tooLong : Bool := false
  /-- how often one path left the same branch open, at most -/
  opens : Nat := 0
  deriving Inhabited
/-- A path in a thread of its own. `task` is dropped when its theorems are in the main thread, and with it the thread's environment. -/
structure Job where
  task : IO.Ref (Option (Task (Except Exception (Expr × Environment))))
  proof : IO.Ref (Option Expr)

structure Cx where
  image : Image
  imgE : Expr
  sctx : Simp.Context
  procs : Simp.SimprocsArray
  maxSteps : Nat := 200000
  /-- the first error of a path, so that the others stop -/
  failed : IO.Ref (Option Exception)
  /-- the one path that runs in a thread. Many at once would keep all their environments until the main thread asks for them -/
  running : IO.Ref (Option Job)
  /-- trial runs of a loop so far for a branch, in the run without summaries. A few are enough -/
  asked : IO.Ref (Std.HashMap Nat Nat)
  /-- the same for loops with a counter in memory -/
  askedCell : IO.Ref (Std.HashMap Nat Nat)
  /-- the run with summaries was started for a counter in memory -/
  cellRun : IO.Ref Bool
  stat : IO.Ref LoopStat
  /-- join the paths of a called routine at its return -/
  join : Bool := false
  /-- paths that have come to the return address of the function -/
  ends : IO.Ref Nat
  /-- another way to prove the whole goal, tried once when there are many paths. It throws if it has the proof, and stops when the run that
  asks for it has failed -/
  other : IO.Ref (Option (IO.Ref (Option Exception) → IO.Ref (Option (Task Unit)) → MetaM Unit))
  /-- the run with summaries from the start and the rules of `Cx.late`, as one more way to prove the whole goal: tried once, when unrolling has made
  more paths than one loop can -/
  lateTry : IO.Ref (Option (IO.Ref (Option Exception) → IO.Ref (Option (Task Unit)) → MetaM Unit))
  /-- this is that run: words are kept in the normal form of their bits (`Wire.lean`), and equations that say nothing are
  dropped after a loop (`dropIdentities`) -/
  late : Bool := false
  /-- that run, once it has started. The paths of this one wait for it: there are two cores -/
  hold : IO.Ref (Option (Task Unit))

structure Site where
  i : Instr
  len : Nat
  pf : Expr

/-- What a step waits for: a condition to split on, or words to enumerate. -/
inductive Want where
  | cond (p : Expr)
  | vars (xs : Array Expr)
  /-- bounds on the number of a word that conditions ask about again and again -/
  | bounds (t : Expr)

structure ES where
  want : Option Want := none
  fresh : Array (MVarId × FVarId) := #[]
  sites : Std.HashMap Nat Site := {}
  done : Std.HashSet ExprStructEq := {}
  steps : Nat := 0
  paths : Nat := 0
  omegas : Nat := 0
  /-- how often facts that link inputs to others did not settle a condition -/
  dull : Std.HashMap UInt64 Nat := {}
  /-- statements about whole words that are proved, or not (`none`) -/
  words : Std.HashMap Expr (Option Expr) := {}
  /-- how often a condition on this word was decided without bounds; only counted while `loops` -/
  asked : Std.HashMap Expr Nat := {}
  loops : Bool := false
  /-- in a trial run of a loop, which is thrown away: a side condition without a proof is left open instead of ending the run -/
  probing : Bool := false
  /-- summarise loops with an unknown number of iterations -/
  summ : Bool := false
  /-- the goal is the start of an iteration that a summary asks for -/
  atHead : Bool := false
  /-- loops that the run is in and that are unrolled -/
  unroll : List (Nat × Nat) := []
  /-- how often each branch was open on this path, and the last branch that was -/
  opens : Std.HashMap Nat Nat := {}
  due : Option Nat := none
  /-- loops on this path that have a summary and are unrolled: a branch in each, and the bound on its iterations -/
  passed : List (Nat × Nat) := []
  /-- heads of loops, once for each trial run on this path that has failed. A routine that is called again may have a summary then, so it takes
  a few failures until the loop isn't asked any more -/
  hopeless : List Nat := []
  /-- the last trial run stopped at a condition that a case split settles -/
  retry : Bool := false
  /-- how often that happened for the head of a loop on this path -/
  retries : Std.HashMap Nat Nat := {}
  /-- facts that speak about a list's first occurrence of a byte -/
  firsts : Std.HashMap FVarId Bool := {}
  /-- in a thread of its own, which starts no other one -/
  inThread : Bool := false
  /-- the step met a load from a table whose index has no bound by the general search -/
  tabOpen : Bool := false
  /-- the rule for long tables may prove such a load: only in the second attempt at a step, when no case split is left (`stepPaths`) -/
  tabLong : Bool := false
  /-- it has proved a load on this path -/
  longTab : Bool := false
  /-- called routines whose paths could not be joined at the return -/
  noJoin : List Nat := []
  /-- called routines, and whether their paths could be joined as far as the code shows -/
  called : List (Nat × Bool) := []
  nat : Std.HashMap FVarId (Expr × Array FVarId) := {}

abbrev X := ReaderT Cx (StateRefT ES MetaM)

def rfl' (ty a : Expr) (u : Level := 1) : Expr := mkApp2 (mkConst ``Eq.refl [u]) ty a
def boolRfl : Expr := rfl' (mkConst ``Bool) (mkConst ``true)

/-- `p` holds by evaluation of its instance in the kernel. -/
def decideK (p : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  return mkApp3 (mkConst ``of_decide_eq_true) p inst boolRfl

/-- As `decideK`, but the kernel evaluates it first, so that a false claim is an error here. -/
def decideChecked (p : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  let e := mkApp2 (mkConst ``Decidable.decide) p inst
  let r ← ofExceptKernelException (← quickWhnf e)
  unless r.isConstOf ``true do throwError "not true: {p}"
  return mkApp3 (mkConst ``of_decide_eq_true) p inst boolRfl

def site (a : Nat) : X (Option Site) := do
  if let some s := (← get).sites[a]? then return some s
  let c ← read
  let some (i, len) := instr c.image (BitVec.ofNat 32 a) | return none
  let v ← mkAppM ``Prod.mk #[toExpr i, toExpr len]
  let lhs := mkApp2 (mkConst ``instr) c.imgE (wordLit a)
  let p ← mkEq lhs (← mkAppM ``Option.some #[v])
  let pf ← mkAuxLemma [] p (← decideK p)
  let s := { i, len := len.toNat, pf := mkConst pf }
  modify fun st => { st with sites := st.sites.insert a s }
  return some s

/-! ### Structural evaluation -/

def structural : NameSet := NameSet.empty
  |>.insert ``oval |>.insert ``ocar |>.insert ``ldv |>.insert ``Alu.val |>.insert ``Alu.flags
  |>.insert ``Sh.val |>.insert ``Sh.carry |>.insert ``Size.trunc |>.insert ``Size.sext |>.insert ``Un.val |>.insert ``mullv
  |>.insert ``bfxVal |>.insert ``rdf |>.insert ``ael |>.insert ``mbase |>.insert ``mwb
  |>.insert ``resR |>.insert ``extend

def finLit? (e : Expr) : MetaM (Option Nat) := do
  match (← getOfNatValue? e ``Fin) with
  | some (v, _) => return some v
  | none => return none

def natLit? (e : Expr) : Option Nat := e.rawNatLit? <|> e.nat?

partial def chunkByte? (c j : Expr) : Option Nat := do
  let #[base, size, blocks] := c.getAppArgs | none
  guard (c.isAppOf ``Chunk.mk)
  let _ := base; let _ ← natLit? size
  let j ← natLit? j
  let rec go (e : Expr) (k : Nat) : Option Nat :=
    match e.getAppFnArgs with
    | (``List.nil, _) => some 0
    | (``List.cons, #[_, x, xs]) => if k == 0 then natLit? x else go xs (k - 1)
    | _ => none
  let b ← go blocks (j / 1024)
  return (b >>> (8 * (j % 1024))) % 256

/-- Whether a load has read writable data of the image as the call finds it. Only a hint for the order of work (`runPaths`): nothing that is proved
depends on it. -/
initialize startRead : IO.Ref Bool ← IO.mkRef false
/-- Contents of writable data of the image at the call: the bytes of the ELF, or the unknown `fD k` in the claim for any start data. The stack is a
variable without an argument, a region is a function of its list. -/
def isStartData (f : Expr) : Bool := f.isAppOfArity ``Chunk.byte 1 || (f.getAppFn.isFVar && f.getAppNumArgs == 1)

/-- Byte `j` of a memory content, for literal `j`. -/
partial def byteAt (m : Expr) (j : Nat) : MetaM (Option Expr) := do
  match m.getAppFnArgs with
  | (``Mm.base, #[f]) =>
    if isStartData f then startRead.set true
    let v := (mkApp f (mkNatLit j)).headBeta
    if v.isAppOfArity ``Chunk.byte 2 then
      if let some b := chunkByte? (v.appFn!.appArg!) (v.appArg!) then
        return some (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit b))
    if v.isAppOfArity ``List.getD 4 then
      let mut l := v.getAppArgs[1]!
      for _ in [0:j] do
        if l.isAppOfArity ``List.cons 3 then l := l.appArg! else return some v
      if l.isAppOfArity ``List.cons 3 then return some l.appFn!.appArg!
    return some v
  | (``Mm.wr, #[o, s, v, m']) =>
    let some o := natLit? o | return none
    let some n := szOf s | return none
    if o ≤ j && j < o + n then
      return some (mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit 32) (mkNatLit (8 * (j - o))) (mkNatLit 8) v)
    else byteAt m' j
  | _ => return none
where
  szOf (s : Expr) : Option Nat := match s.constName? with
    | some ``Size.b => some 1 | some ``Size.h => some 2 | some ``Size.w => some 4 | _ => none

def bvApp (n w : Nat) (a : Expr) : Expr := mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit w) (mkNatLit n) a

/-- Value of a load at a literal offset, equal by evaluation. -/
partial def loadAt (sz : Expr) (off : Nat) (m : Expr) : MetaM (Option Expr) := do
  let some n := byteAt.szOf sz | return none
  let rec go (m : Expr) : MetaM (Option Expr) := do
    match m.getAppFnArgs with
    | (``Mm.wr, #[o, s, v, m']) =>
      let some o := natLit? o | return none
      let some k := byteAt.szOf s | return none
      if o == off && k == n then return some (mkApp2 (mkConst ``Size.trunc) sz v)
      else if o + k ≤ off || off + n ≤ o then go m'
      else bytes m
    | _ => bytes m
  go m
where
  bytes (m : Expr) : MetaM (Option Expr) := do
    let n := (byteAt.szOf sz).getD 0
    let mut bs := #[]
    for j in [0:n] do
      let some b ← byteAt m (off + j) | return none
      bs := bs.push b
    -- all literal: one number
    let lits := bs.map fun b => if b.isAppOfArity ``BitVec.ofNat 2 then natLit? b.appArg! else none
    if lits.all (·.isSome) then
      return some (wordLit (lits.foldr (fun b a => b.get! + 256 * a) 0))
    match n with
    | 1 => return some (bvApp 32 8 bs[0]!)
    | 2 => return some (bvApp 32 16 (bvAppend 8 8 bs[1]! bs[0]!))
    | _ => return some (bvAppend 24 8 (bvAppend 16 8 (bvAppend 8 8 bs[3]! bs[2]!) bs[1]!) bs[0]!)

def markDone (e : Expr) : X Expr := do
  modify fun s => { s with done := s.done.insert ⟨e⟩ }; return e

partial def listLen? (e : Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``List.nil, _) => some 0
  | (``List.cons, #[_, _, xs]) => (listLen? xs).map (· + 1)
  | (``List.map, #[_, _, _, xs]) => listLen? xs
  | _ => none

partial def natEval (e : Expr) : Option Nat :=
  if let some n := natLit? e then some n else
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← natEval a) * (← natEval b)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← natEval a) + (← natEval b)
  | (``List.length, #[_, l]) => listLen? l
  | _ => none

/-- Unfold the vocabulary of the rules down to operations on words. The result is equal by evaluation. -/
partial def ev (e : Expr) : X Expr := do
  if e.isFVar || e.isRawNatLit || e.isConst || e.isSort then return e
  if (← get).done.contains ⟨e⟩ then return e
  let e := e.headBeta
  match e with
  | .mdata _ e => return ← ev e
  | .letE _ _ v b _ => return ← ev (b.instantiate1 (← ev v))
  | .lam .. | .forallE .. => return e
  | .proj .. => match ← reduceProj? e with
    | some e => return ← ev e
    | none => return e
  | _ => pure ()
  let fn := e.getAppFn
  let .const n _ := fn | return e
  let args := e.getAppArgs
  if ← isMatcher n then
    let r ← whnfCore e
    if r == e then return e
    return ← ev r
  if n == ``regs && args.size == 17 then
    let some k ← finLit? args[16]! | throwError "register index {args[16]!}"
    return ← markDone args[k]!
  if n == ``gt && args.size == 3 then
    let some k ← finLit? args[2]! | throwError "register index"
    if k == 15 then
      let some p := wordLit? args[1]! | throwError "pc"
      return wordLit (p + 4)
    return ← ev (mkApp args[0]! args[2]!)
  if n == ``spv && args.size == 2 then
    let some k ← finLit? args[0]! | throwError "register index"
    if k == 13 then
      return ← ev (← mkAppM ``HAnd.hAnd #[args[1]!, wordLit 0xFFFFFFFC])
    return ← ev args[1]!
  if n == ``Mm.load && args.size == 3 then
    let off ← ev args[1]!
    if let some o ← evalNat off |>.run then
      if let some v ← loadAt args[0]! o args[2]! then return ← ev v
    return e
  if n == ``ite && args.size == 5 then
    if let some b ← boolCond? args[1]! then
      return ← ev (if b then args[3]! else args[4]!)
    let a ← ev args[3]!; let b ← ev args[4]!
    return mkAppN fn #[args[0]!, args[1]!, args[2]!, a, b]
  if n == ``Flags.c && args.size == 1 then return e
  if n == ``BitVec.ofNat && args.size == 2 then
    if natLit? args[1]! |>.isSome then return e
    if let some k := natEval args[1]! then return mkApp2 fn args[0]! (mkNatLit k)
    return e
  if structural.contains n then
    let args ← args.mapM fun a => do if a.isApp then ev a else pure a
    let e' := mkAppN fn args
    let some r ← delta? e' | return e'
    let r ← whnfCore r.headBeta
    if r == e' then return e'
    return ← ev r
  if n == ``HMul.hMul || n == ``HAdd.hAdd then
    if args[0]!.isConstOf ``Nat then if let some k := natEval e then return mkNatLit k
  if arith.contains n then
    return mkAppN fn (← args.mapM fun a => do if a.isApp then ev a else pure a)
  return e
where
  arith : NameSet := NameSet.empty |>.insert ``HAdd.hAdd |>.insert ``HSub.hSub |>.insert ``HMul.hMul |>.insert ``HDiv.hDiv
    |>.insert ``HMod.hMod |>.insert ``HAnd.hAnd |>.insert ``HOr.hOr |>.insert ``HXor.hXor |>.insert ``Complement.complement
    |>.insert ``HShiftLeft.hShiftLeft |>.insert ``HShiftRight.hShiftRight |>.insert ``BitVec.sshiftRight |>.insert ``BitVec.rotateRight
    |>.insert ``BitVec.setWidth |>.insert ``BitVec.signExtend |>.insert ``BitVec.extractLsb' |>.insert ``HAppend.hAppend
    |>.insert ``BitVec.toNat |>.insert ``BitVec.sdiv |>.insert ``BitVec.clz |>.insert ``BitVec.reverse |>.insert ``BitVec.ofBool
    |>.insert ``BitVec.getLsbD |>.insert ``subFlags |>.insert ``addFlags |>.insert ``logicFlags |>.insert ``sbcFlags
    |>.insert ``decide |>.insert ``LE.le |>.insert ``not |>.insert ``and |>.insert ``or |>.insert ``Eq |>.insert ``Bool.toNat
    |>.insert ``BitVec.msb |>.insert ``BEq.beq |>.insert ``bne
  boolCond? (p : Expr) : X (Option Bool) := do
    -- `b = true` for a literal `b`
    let_expr Eq ty a b := p | return none
    if ty.isConstOf ``Bool && b.isConstOf ``true then
      if a.isConstOf ``true then return some true
      if a.isConstOf ``false then return some false
    if ty.isConstOf ``Nat then
      if let some a ← (evalNat a).run then
        if let some b ← (evalNat b).run then return some (a == b)
    return none

/-- Simplify a value. -/
def sv (e : Expr) : X Simp.Result := do
  if e.isFVar || (wordLit? e).isSome then return { expr := e }
  let c ← read
  return (← simp e c.sctx c.procs).1

/-! ### Registers -/

def updName (k : Nat) : Name := Name.mkSimple s!"upd{k}" |> (`CortexM.Prove ++ ·)

/-- The register expression as `upd (upd (regs ..) k v) ..` with evaluated values. Equal by evaluation. -/
partial def evRegs (e : Expr) : X Expr := do
  let e := e.headBeta
  match e.getAppFnArgs with
  | (``regs, _) => return e
  | (``upd, #[r, k, v]) => return mkApp3 (mkConst ``upd) (← evRegs r) k (← ev v)
  | (``updl, #[r, c, off, is]) =>
    match is.getAppFnArgs with
    | (``List.nil, _) => evRegs r
    | (``List.cons, #[_, i, is]) =>
      let some o := natLit? off <|> natEval off | throwError "offset"
      let v := mkApp3 (mkConst ``Mm.load) (mkConst ``Size.w) (mkNatLit o) c
      evRegs (mkApp4 (mkConst ``updl) (mkApp3 (mkConst ``upd) r i v) c (mkNatLit (o + 4)) is)
    | _ => throwError "register list"
  | (``awb, #[a, r, r']) =>
    match a.getAppFnArgs with
    | (``Addr.pre, #[rn, d]) | (``Addr.post, #[rn, d]) =>
      evRegs (mkApp3 (mkConst ``upd) r' rn (mkApp2 (mkConst ``spv) rn (wAdd (mkApp r rn) d)))
    | _ => evRegs r'
  | (``ite, #[_, c, _, a, b]) =>
    match ← ev.boolCond? c with
    | some true => evRegs a
    | some false => evRegs b
    | none => throwError "registers under a condition"
  | _ => throwError "registers {e}"

/-- Normal form `regs ..` of the result of `evRegs`, with a proof. -/
partial def normRegs (e : Expr) : X (Expr × Option Expr) := do
  match e.getAppFnArgs with
  | (``regs, _) => return (e, none)
  | (``upd, #[r, k, v]) =>
    let (r', pr?) ← normRegs r
    let some k' ← finLit? k | throwError "register index"
    let res ← sv v
    let v' ← markDone res.expr
    let args := r'.getAppArgs
    let new := mkAppN r'.getAppFn (args.set! k' v')
    let base := mkAppN (mkConst (updName k')) (args.push v')
    if res.proof?.isNone && pr?.isNone && v == v' then return (new, some base)
    let pv ← match res.proof? with | some p => pure p | none => mkEqRefl v'
    let pr ← match pr? with | some p => pure p | none => mkEqRefl r'
    let h := mkAppN (mkConst ``upd_congr) #[r, r', v, v', k, pr, pv]
    return (new, some (mkApp6 (mkConst ``Eq.trans [1]) (← inferType r') e (mkApp3 (mkConst ``upd) r' k v') new h base))
  | _ => throwError "registers {e}"

def listLits (e : Expr) : MetaM (Array Expr) := do
  let mut e := e; let mut r := #[]
  repeat
    match e.getAppFnArgs with
    | (``List.cons, #[_, x, xs]) => r := r.push x; e := xs
    | (``List.nil, _) => return r
    | _ => throwError "list literal expected: {e}"
  return r

/-- Contents with evaluated values, equal by evaluation. -/
partial def evC (e : Expr) : X Expr := do
  match e.getAppFnArgs with
  | (``List.set, #[_, l, k, m]) =>
    let some k' := natLit? k | throwError "segment index"
    let m' ← evM m
    let xs ← listLits l
    mkListLit (mkConst ``Mm) (xs.set! k' m').toList
  | _ => return e
where
  evM (m : Expr) : X Expr := do
    match m.getAppFnArgs with
    | (``Mm.wr, #[o, s, v, m0]) => return mkApp4 (mkConst ``Mm.wr) o s (← ev v) m0
    | (``wrl, #[c, off, vs]) =>
      let xs ← words vs
      let some o := natLit? off <|> natEval off | throwError "offset"
      let mut cur := c; let mut o := o
      for x in xs do
        cur := mkApp4 (mkConst ``Mm.wr) (mkNatLit o) (mkConst ``Size.w) (← ev x) cur; o := o + 4
      return cur
    | _ => return m
  words (vs : Expr) : MetaM (Array Expr) := do
    match vs.getAppFnArgs with
    | (``List.map, #[_, _, f, l]) => return (← listLits l).map fun x => mkApp f x
    | _ => listLits vs

/-- Simplify the value of the last store. -/
def normC (e : Expr) (k? : Option Nat) : X (Expr × Option Expr) := do
  let some k := k? | return (e, none)
  let xs ← listLits e
  match xs[k]!.getAppFnArgs with
  | (``Mm.wr, #[o, s, v, m0]) =>
    let r ← sv v
    let v' ← markDone r.expr
    let new ← mkListLit (mkConst ``Mm) (xs.set! k (mkApp4 (mkConst ``Mm.wr) o s v' m0)).toList
    match r.proof? with
    | none => return (new, none)
    | some p =>
      let f ← withLocalDeclD `v wordTy fun x => do
        mkLambdaFVars #[x] (← mkListLit (mkConst ``Mm) (xs.set! k (mkApp4 (mkConst ``Mm.wr) o s x m0)).toList)
      let h ← mkCongrArg f p
      return (new, some (mkApp4 (mkConst ``eqHint) (← inferType e) e new h))
  | _ => return (e, none)

/-- Flags with evaluated values, and without the results that a later one covers. Equal by evaluation. -/
def evFlags (e : Expr) : X Expr := do
  let e1 ← ev e
  match e1.getAppFnArgs with
  | (``logicFlags, #[f, c, r]) => if f.isAppOfArity ``logicFlags 3 then return mkApp3 (mkConst ``logicFlags) f.getAppArgs[0]! c r else return e1
  | _ => return e1

def normFlags (e : Expr) : X (Expr × Option Expr) := do
  match e.getAppFnArgs with
  | (``ite, #[t, p, i, a, b]) =>
    if a == b then return (a, some (mkApp4 (mkConst ``ite_self [1]) t p i a))
    return (e, none)
  | (``logicFlags, #[f, c, r]) =>
    let r' ← sv r
    if r'.proof?.isSome || r'.expr != r then
      let g := mkApp2 (mkConst ``logicFlags) f c
      return (mkApp g r'.expr, some (← mkCongrArg g (← r'.getProof)))
    return (e, none)
  | (``subFlags, #[a, b, _]) =>
    let ra ← sv a; let rb ← sv b
    if ra.proof?.isSome || rb.proof?.isSome then
      let new := mkApp3 (mkConst ``subFlags) ra.expr rb.expr (wSub ra.expr rb.expr)
      return (new, some (mkApp6 (mkConst ``subFlags_congr) a ra.expr b rb.expr (← ra.getProof) (← rb.getProof)))
    return (e, none)
  | (``addFlags, #[a, b, c, _]) =>
    if c.isConstOf ``false then
      if let some k := wordLit? b then
        if k != 0 && k != 2 ^ 31 then
          let b' := wordLit k; let nb := wNeg b'
          let ne (n : Nat) : MetaM Expr := do decideK (← mkAppM ``Ne #[b', wordLit n])
          let h := mkApp4 (mkConst ``addFlags_neg) a b' (← ne 0) (← ne (2 ^ 31))
          let _ := nb
          let nb' := wordLit (2 ^ 32 - k)
          let mid := mkApp3 (mkConst ``subFlags) a nb (wSub a nb)
          let new := mkApp3 (mkConst ``subFlags) a nb' (wSub a nb')
          let h2 := mkApp6 (mkConst ``subFlags_congr) a a nb nb' (← mkEqRefl a) (← mkEqRefl nb')
          return (new, some (mkApp6 (mkConst ``Eq.trans [1]) (mkConst ``Flags) e mid new h h2))
    return (e, none)
  | _ => return (e, none)

/-- Values that occur in registers, flags and stores. -/
partial def valuesOf (r f C : Expr) : Array Expr := Id.run do
  let mut out := #[]
  if r.isAppOf ``regs then out := r.getAppArgs
  out := flagVals f out
  let mut c := C
  while c.isAppOfArity ``List.cons 3 do
    out := memVals c.appFn!.appArg! out
    c := c.appArg!
  return out.filter fun v => v.isApp && (wordLit? v).isNone
where
  memVals (m : Expr) (out : Array Expr) : Array Expr := Id.run do
    let mut m := m; let mut out := out
    while m.isAppOfArity ``Mm.wr 4 do
      out := out.push m.appFn!.appArg!; m := m.appArg!
    return out
  flagVals (f : Expr) (out : Array Expr) : Array Expr :=
    match f.getAppFnArgs with
    | (``logicFlags, #[f0, c, r]) => flagVals f0 ((out.push r).push c)
    | (``subFlags, #[a, b, _]) => (out.push a).push b
    | (``addFlags, #[a, b, c, _]) => ((out.push a).push b).push c
    | (``sbcFlags, #[a, b, c, _]) => ((out.push a).push b).push c
    | (``ite, #[_, _, _, a, b]) => flagVals a (flagVals b (out.push f))
    | _ => out

end CortexM.Prove
