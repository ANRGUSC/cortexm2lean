import CortexM.Prove.Truth
import CortexM.Prove.Start
import Lean
/-! Reads a goal about few input bits as truth tables, see `Truth.lean`. -/
namespace CortexM.Prove
open Lean Meta CortexM.Machine

inductive TK where
  | lit (n : Nat)
  | atom (i : Nat)
  | add | mul | and | or | xor | sub | shl | shr | ite
  | mod (k : Nat) | div (k : Nat)
  | tab (f : Expr) (get : Expr) (vals : Array Nat) (k w : Nat)
  | cast (h : Expr)          -- the expression equals that of the argument
  | same                     -- equal by evaluation
  | peq | plt | ple | pnot | pand | por | pimp | piff | ptrue | pfalse
  deriving Inhabited

structure TN where
  k : TK
  args : Array Nat
  e : Expr
  prop : Bool
  /-- depends on input bits (bit set of atoms) -/
  sup : Nat := 0
  deriving Inhabited

structure TAtom where
  e : Expr  -- a number
  w : Nat
  h : Expr  -- `e < 2 ^ w`
  deriving Inhabited

structure TSt where
  nodes : Array TN := #[]
  cache : Std.HashMap Expr Nat := {}
  atoms : Array TAtom := #[]
  fixed : Bool := false
  narrow : Expr → MetaM (Option (Nat × Expr)) := fun _ => return none
  /-- proves a side condition about few bits -/
  prove : Expr → MetaM (Option Expr) := fun _ => return none
  bits : Nat := 0
  limit : Nat := 40

abbrev TM := StateRefT TSt MetaM

def TM.push (n : TN) : TM Nat := do
  let s ← get
  let sup := n.args.foldl (fun x i => x ||| s.nodes[i]!.sup) n.sup
  set { s with nodes := s.nodes.push { n with sup } }
  return s.nodes.size

def natLitT (n : Nat) : Expr := mkRawNatLit n
def closedNat? (e : Expr) : MetaM (Option Nat) := do
  if let some n := e.nat? <|> e.rawNatLit? then return some n
  if e.hasFVar || e.hasMVar then return none
  match ← quickWhnf e with
  | .ok r => return r.rawNatLit? <|> r.nat?
  | .error _ => return none
def log2? (n : Nat) : Option Nat := if n != 0 && 2 ^ n.log2 == n then some n.log2 else none

def isBV? (ty : Expr) : MetaM (Option Nat) := do
  let ty ← whnfR ty
  let_expr BitVec w := ty | return none
  closedNat? w

/-- Right side of an equation. -/
def eqRhs (h : Expr) : MetaM Expr := do
  let some (_, _, r) := (← instantiateMVars (← inferType h)).eq? | throwError "equation"
  return r

/-- One step of evaluation of a term that no rule covers. -/
def tStep? (e : Expr) : MetaM (Option Expr) := do
  let r ← whnfCore e
  if r != e then return some r
  if let .const n _ := e.getAppFn then
    if [`BitVec, `Nat, `Int].contains n.getPrefix && n != ``Nat.repeat then return none
  let some r ← unfoldDefinition? e | return none
  let r := (← whnfCore r)
  if r == e then return none else return some r

def boolEqT (e : Expr) : MetaM Expr := do return mkExpectedPropHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)) (← mkEq e (mkConst ``true))
def litEq (a : Expr) (n : Nat) : MetaM Expr := do
  let two ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit n]
  boolEqT (mkApp2 (mkConst ``Nat.beq) a two)
def litLe (a b : Nat) : MetaM Expr := boolEqT (mkApp2 (mkConst ``Nat.ble) (mkNatLit a) (mkNatLit b))

theorem sum_flip (a c r : Nat) : r * c + a = a + c * r := by rw [Nat.add_comm, Nat.mul_comm]

/-- Write a number as `a + c * r` with `a < c = 2 ^ j`. Gives `a`, `c`, `j`, `r`, the proof of `x = a + c * r` and of `a < 2 ^ j`. -/
partial def asSum (prove : Expr → MetaM (Option Expr)) (x : Expr) (fuel : Nat := 4) : MetaM (Option (Expr × Expr × Nat × Expr × Expr × Expr)) := do
  let x := x.consumeMData
  let fin (a c r h : Expr) : MetaM (Option (Expr × Expr × Nat × Expr × Expr × Expr)) := do
    let some n ← closedNat? c | return none
    let some j := log2? n | return none
    let lt ← mkAppM ``LT.lt #[a, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit j]]
    if let (``BitVec.toNat, #[w, b]) := a.getAppFnArgs then
      if let some w := ← closedNat? w then
        if w ≤ j then return some (a, c, j, r, h, mkExpectedPropHint (← mkAppM ``tn_lt #[b, mkNatLit j, ← litLe w j]) lt)
    let some hl ← prove lt | return none
    return some (a, c, j, r, h, hl)
  match x.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    if let (``HMul.hMul, #[_, _, _, _, c, r]) := b.getAppFnArgs then
      if (← closedNat? c).isSome then return ← fin a c r (← mkEqRefl x)
    if let (``HMul.hMul, #[_, _, _, _, r, c]) := a.getAppFnArgs then
      if (← closedNat? c).isSome then return ← fin b c r (mkApp3 (mkConst ``sum_flip) b c r)
    return none
  | (``BitVec.toNat, #[_, y]) =>
    let (``HAppend.hAppend, #[_, _, _, _, u, v]) := y.getAppFnArgs | return none
    let h ← mkAppM ``tn_app #[u, v]
    let some (a, c, j, r, h', hl) ← asSum prove (← eqRhs h) | return none
    return some (a, c, j, r, ← mkEqTrans h h', hl)
  | (n, _) =>
    if fuel == 0 || n == .anonymous || [``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HSub.hSub, ``ite, ``List.getD, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor].contains n then return none
    let some x' ← tStep? x | return none
    asSum prove x' (fuel - 1)

theorem ite_eq_left_side {α : Type} {c : Prop} [Decidable c] (a b d : α) : ((if c then a else b) = d) = if c then a = d else b = d := by split <;> rfl
theorem eq_comm' {α : Type} (a b : α) : (a = b) = (b = a) := propext ⟨Eq.symm, Eq.symm⟩
theorem some_none {α : Type} (x : α) : (some x = none) = False := by simp
theorem none_some {α : Type} (x : α) : (none = some x) = False := by simp

mutual
partial def rNat (e : Expr) : TM Nat := do
  let e := e.consumeMData
  if let some i := (← get).cache[e]? then return i
  let i ← go e
  modify fun s => { s with cache := s.cache.insert e i }
  return i
where
  bin (k : TK) (a b : Expr) (e : Expr) : TM Nat := do
    let x ← rNat a; let y ← rNat b
    TM.push { k, args := #[x, y], e, prop := false }
  viaEq (e : Expr) (h : Expr) : TM Nat := do
    let r ← rNat (← eqRhs h)
    TM.push { k := .cast h, args := #[r], e, prop := false }
  atom (e x : Expr) (w : Nat) : TM Nat := do
    if let some i := (← get).nodes.findIdx? fun n => n.k matches .atom _ && n.e.appArg! == x then
      return ← TM.push { k := .same, args := #[i], e, prop := false }
    if (← get).fixed then throwError "new atom {e}"
    let (w, h) ← match ← (← get).narrow e with
      | some (k, h) => if k < w then pure (k, h) else pure (w, ← mkAppM ``BitVec.isLt #[x])
      | none => pure (w, ← mkAppM ``BitVec.isLt #[x])
    let s ← get
    if s.bits + w > s.limit then throwError "too many input bits: {e}"
    set { s with atoms := s.atoms.push { e, w, h }, bits := s.bits + w }
    TM.push { k := .atom s.atoms.size, args := #[], e, prop := false, sup := 1 <<< s.atoms.size }
  /-- `f i` for a closed `f` where `i` has few bits. -/
  table (e f i : Expr) : TM Nat := do
    let x ← rNat i
    -- the width of the index is known after evaluation, so all of its bits up to 12
    TM.push { k := .tab f f #[] 0 0, args := #[x], e, prop := false }
  go (e : Expr) : TM Nat := do
    if let some n ← closedNat? e then return ← TM.push { k := .lit n, args := #[], e, prop := false }
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => bin .add a b e
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      if (← closedNat? b).isNone then
        if let (``HPow.hPow, #[_, _, _, _, two, y]) := b.getAppFnArgs then
          if (← closedNat? two) == some 2 then
            let x ← rNat a; let y ← rNat y
            return ← TM.push { k := .shl, args := #[x, y], e, prop := false }
      bin .mul a b e
    | (``HSub.hSub, #[_, _, _, _, a, b]) => bin .sub a b e
    | (``HAnd.hAnd, #[_, _, _, _, a, b]) => bin .and a b e
    | (``HOr.hOr, #[_, _, _, _, a, b]) => bin .or a b e
    | (``HXor.hXor, #[_, _, _, _, a, b]) => bin .xor a b e
    | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``pow_shl #[a, b])
    | (``HShiftRight.hShiftRight, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``pow_shr #[a, b])
    | (``HMod.hMod, #[_, _, _, _, a, b]) =>
      let some n ← closedNat? b | throwError "mod {e}"
      let some k := log2? n | throwError "mod {e}"
      let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``HMod.hMod #[x, b])
      if let (``HDiv.hDiv, #[_, _, _, _, x, d]) := a.getAppFnArgs then
        if let some q := (← closedNat? d).bind log2? then
          if let some (u, c, j, r, h, hl) ← asSum (← get).prove x then
            if j ≤ q then
              let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[x, d], b])
              let g ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``HMod.hMod #[x, b])
              let h2 ← mkAppOptM ``sum_div #[some u, some r, some c, some d, some (mkNatLit j), some (mkNatLit q), some hl, some (← litEq c j), some (← litEq d q), some (← litLe j q)]
              let h ← mkEqTrans (← mkCongrArg f h) (← mkCongrArg g h2)
              let some (_, _, rhs) := (← instantiateMVars (← inferType h)).eq? | throwError "sum"
              return ← viaEq e (mkExpectedPropHint h (← mkEq e rhs.headBeta))
            return ← viaEq e (← mkAppOptM ``div_low #[some x, some d, some b, some (mkNatLit q), some (mkNatLit k), some (← litEq d q), some (← litEq b k)])
      if let some (u, c, j, r, h, hl) ← asSum (← get).prove a then
        if j ≤ k then
          return ← viaEq e (← mkEqTrans (← mkCongrArg f h) (← mkAppOptM ``sum_mod #[some u, some r, some c, some b, some (mkNatLit j), some (mkNatLit k), some hl, some (← litEq c j), some (← litEq b k), some (← litLe j k)]))
        else return ← viaEq e (← mkEqTrans (← mkCongrArg f h) (← mkAppOptM ``sum_low #[some u, some r, some c, some b, some (mkNatLit j), some (mkNatLit k), some (← litEq c j), some (← litEq b k), some (← litLe k j)]))
      let x ← rNat a
      TM.push { k := .mod k, args := #[x], e, prop := false }
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      match ← closedNat? b with
      | some n =>
        if let (``HDiv.hDiv, #[_, _, _, _, x, c]) := a.getAppFnArgs then
          if (← closedNat? c).isSome then return ← viaEq e (mkApp3 (mkConst ``Nat.div_div_eq_div_mul) x c b)
        let some k := log2? n | throwError "div {e}"
        if let some (u, c, j, r, h, hl) ← asSum (← get).prove a then
          if j ≤ k then
            let f ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``HDiv.hDiv #[x, b])
            return ← viaEq e (← mkEqTrans (← mkCongrArg f h) (← mkAppOptM ``sum_div #[some u, some r, some c, some b, some (mkNatLit j), some (mkNatLit k), some hl, some (← litEq c j), some (← litEq b k), some (← litLe j k)]))
        let x ← rNat a
        TM.push { k := .div k, args := #[x], e, prop := false }
      | none =>
        let (``HPow.hPow, #[_, _, _, _, two, y]) := b.getAppFnArgs | throwError "div {e}"
        unless (← closedNat? two) == some 2 do throwError "div {e}"
        let x ← rNat a; let y ← rNat y
        TM.push { k := .shr, args := #[x, y], e, prop := false }
    | (``Min.min, #[_, _, a, b]) => viaEq e (← mkAppM ``Nat.min_def #[] >>= fun h => return mkApp2 h a b)
    | (``Max.max, #[_, _, a, b]) => viaEq e (← mkAppM ``Nat.max_def #[] >>= fun h => return mkApp2 h a b)
    | (``ite, #[_, p, _, a, b]) =>
      let c ← rProp p
      match (← get).nodes[c]!.k with
      | _ =>
        let x ← rNat a; let y ← rNat b
        TM.push { k := .ite, args := #[c, x, y], e, prop := false }
    | (``cond, #[_, b, x, y]) => viaEq e (← mkAppM ``cond_ite #[b, x, y])
    | (``Bool.toNat, #[b]) => viaEq e (← mkAppM ``tn_boolNat #[b])
    | (``List.getD, #[_, l, i, d]) =>
      if !l.hasFVar && !d.hasFVar && (← closedNat? i).isNone then
        let f := mkLambda `i .default (mkConst ``Nat) (mkApp4 e.getAppFn (mkConst ``Nat) l (.bvar 0) d)
        table e f i
      else unfold e
    | (``BitVec.toNat, #[w, x]) =>
      let x := x.consumeMData
      let some wn ← closedNat? w | throwError "width {w}"
      match x.getAppFnArgs with
      | (``BitVec.ofNat, #[_, n]) => viaEq e (← mkAppM ``BitVec.toNat_ofNat #[n, w])
      | (``BitVec.ofNatLT, #[_, n, _]) =>
        let r ← rNat n
        TM.push { k := .same, args := #[r], e, prop := false }
      | (``HAdd.hAdd, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_add #[a, b])
      | (``HSub.hSub, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``tn_sub #[a, b])
      | (``HMul.hMul, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_mul #[a, b])
      | (``Neg.neg, #[_, _, a]) => viaEq e (← mkAppM ``tn_neg #[a])
      | (``HAnd.hAnd, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_and #[a, b])
      | (``HOr.hOr, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_or #[a, b])
      | (``HXor.hXor, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``BitVec.toNat_xor #[a, b])
      | (``Complement.complement, #[_, _, a]) => viaEq e (← mkAppM ``tn_not #[a])
      | (``HShiftLeft.hShiftLeft, #[_, t, _, _, a, n]) =>
        if (← whnfR t).isAppOf ``BitVec then viaEq e (← mkAppM ``tn_shl #[a, ← mkAppM ``BitVec.toNat #[n]]) else viaEq e (← mkAppM ``tn_shl #[a, n])
      | (``HShiftRight.hShiftRight, #[_, t, _, _, a, n]) =>
        if (← whnfR t).isAppOf ``BitVec then viaEq e (← mkAppM ``tn_shr #[a, ← mkAppM ``BitVec.toNat #[n]]) else viaEq e (← mkAppM ``tn_shr #[a, n])
      | (``BitVec.sshiftRight, #[_, a, n]) => viaEq e (← mkAppM ``tn_asr #[a, n])
      | (``BitVec.rotateRight, #[_, a, n]) => viaEq e (← mkAppM ``tn_ror #[a, n])
      | (``BitVec.extractLsb', #[_, o, n, a]) => viaEq e (← mkAppM ``tn_ext #[a, o, n])
      | (``BitVec.setWidth, #[_, v, a]) => viaEq e (← mkAppM ``BitVec.toNat_setWidth #[v, a])
      | (``BitVec.zeroExtend, #[_, v, a]) => viaEq e (← mkAppM ``BitVec.toNat_setWidth #[v, a])
      | (``BitVec.signExtend, #[_, v, a]) => viaEq e (← mkAppOptM ``tn_sext #[none, some v, some a])
      | (``HAppend.hAppend, #[_, _, _, _, a, b]) => viaEq e (← mkAppM ``tn_app #[a, b])
      | (``BitVec.append, #[_, _, a, b]) => viaEq e (← mkAppM ``tn_app #[a, b])
      | (``BitVec.ofBool, #[b]) => viaEq e (← mkAppM ``tn_ofBool #[b])
      | (``ite, #[_, p, inst, a, b]) => viaEq e (← mkAppOptM ``tn_ite #[none, some a, some b, some p, some inst])
      | (``cond, #[_, b, u, v]) =>
        let r ← rNat (← mkAppM ``BitVec.toNat #[← mkAppM ``ite #[← mkEq b (mkConst ``true), u, v]])
        TM.push { k := .cast (← mkCongrArg (mkApp (mkConst ``BitVec.toNat) w) (← mkAppM ``cond_ite #[b, u, v])), args := #[r], e, prop := false }
      | (``Mem.read, #[m, sz, a]) =>
        if m.hasFVar then atom e x wn else
        let (``HAdd.hAdd, #[_, _, _, _, i, k]) := a.getAppFnArgs | atom e x wn
        if k.hasFVar then atom e x wn else
        let h := mkAppN (mkConst ``read_idx) #[m, sz, i, k]
        let r ← eqRhs h
        let x ← table r r.appFn! r.appArg!
        TM.push { k := .cast h, args := #[x], e, prop := false }
      | (``List.getD, #[t, l, i, d]) =>
        if !l.hasFVar && !d.hasFVar && (← closedNat? i).isNone then
          let f := mkLambda `i .default (mkConst ``Nat) (mkApp2 e.getAppFn w (mkApp4 x.getAppFn t l (.bvar 0) d))
          table e f i
        else if (← closedNat? i).isSome && !l.isFVar then
          let l' ← whnfList l ((← closedNat? i).get! + 1)
          let some x' := nth l' ((← closedNat? i).get!) d | atom e x wn
          let r ← rNat (mkApp2 e.getAppFn w x')
          TM.push { k := .same, args := #[r], e, prop := false }
        else atom e x wn
      | _ =>
        if x.isFVar then atom e x wn else
        match ← tStep? x with
        | some x' =>
          let r ← rNat (mkApp2 e.getAppFn w x')
          TM.push { k := .same, args := #[r], e, prop := false }
        | none => atom e x wn
    | _ => unfold e
  bvW (a : Expr) : MetaM Expr := do
    let_expr BitVec w := ← whnfR (← inferType a) | throwError "width"
    return w
  unfold (e : Expr) : TM Nat := do
    let some e' ← tStep? e | throwError "number {e}"
    let r ← rNat e'
    TM.push { k := .same, args := #[r], e, prop := false }
  whnfList (l : Expr) (n : Nat) : MetaM Expr := do
    if n == 0 then return l
    let l ← whnf l
    let_expr List.cons t x xs := l | return l
    return mkApp3 l.getAppFn t x (← whnfList xs (n - 1))
  nth (l : Expr) (i : Nat) (d : Expr) : Option Expr :=
    match l.getAppFnArgs with
    | (``List.cons, #[_, x, xs]) => if i == 0 then some x else nth xs (i - 1) d
    | (``List.nil, _) => some d
    | _ => none

partial def rProp (e : Expr) : TM Nat := do
  let e := e.consumeMData
  if let some i := (← get).cache[e]? then return i
  let i ← go e
  modify fun s => { s with cache := s.cache.insert e i }
  return i
where
  viaEq (e : Expr) (h : Expr) : TM Nat := do
    let r ← rProp (← eqRhs h)
    TM.push { k := .cast h, args := #[r], e, prop := true }
  same (e e' : Expr) : TM Nat := do
    let r ← rProp e'
    TM.push { k := .same, args := #[r], e, prop := true }
  binN (k : TK) (a b : Expr) (e : Expr) : TM Nat := do
    let x ← rNat a; let y ← rNat b
    TM.push { k, args := #[x, y], e, prop := true }
  binP (k : TK) (a b : Expr) (e : Expr) : TM Nat := do
    let x ← rProp a; let y ← rProp b
    TM.push { k, args := #[x, y], e, prop := true }
  toN (a : Expr) : MetaM Expr := mkAppM ``BitVec.toNat #[a]
  isNat (t : Expr) : MetaM Bool := return (← whnfR t).isConstOf ``Nat
  go (e : Expr) : TM Nat := do
    if let .forallE _ p q _ := e then
      if q.hasLooseBVars then throwError "quantifier"
      return ← binP .pimp p q e
    match e.getAppFnArgs with
    | (``True, _) => TM.push { k := .ptrue, args := #[], e, prop := true }
    | (``False, _) => TM.push { k := .pfalse, args := #[], e, prop := true }
    | (``And, #[p, q]) => binP .pand p q e
    | (``Or, #[p, q]) => binP .por p q e
    | (``Not, #[p]) => do let x ← rProp p; TM.push { k := .pnot, args := #[x], e, prop := true }
    | (``Ne, #[t, a, b]) => same e (mkNot (mkApp3 (mkConst ``Eq [1]) t a b))
    | (``Iff, #[p, q]) => do
      let r ← rProp (← mkEq p q)
      TM.push { k := .cast (← mkAppM ``propext #[← mkAppM ``Iff.intro #[← mkAppM ``propext #[], ← mkAppM ``Eq.to_iff #[]]]), args := #[r], e, prop := true }
    | (``LT.lt, #[t, _, a, b]) =>
      if ← isNat t then binN .plt a b e else if (← isBV? t).isSome then same e (← mkAppM ``LT.lt #[← toN a, ← toN b]) else throwError "order {e}"
    | (``LE.le, #[t, _, a, b]) =>
      if ← isNat t then binN .ple a b e else if (← isBV? t).isSome then same e (← mkAppM ``LE.le #[← toN a, ← toN b]) else throwError "order {e}"
    | (``GT.gt, #[_, _, a, b]) => same e (← mkAppM ``LT.lt #[b, a])
    | (``GE.ge, #[_, _, a, b]) => same e (← mkAppM ``LE.le #[b, a])
    | (``ite, #[_, p, inst, a, b]) => viaEq e (mkApp4 (mkConst ``itep) p a b inst)
    | (``Eq, #[t, a, b]) =>
      if ← isNat t then return ← binN .peq a b e
      if (← isBV? t).isSome then return ← viaEq e (← mkAppM ``bv_eq #[a, b])
      let t ← whnfR t
      if t.isProp then return ← binP .piff a b e
      if t.isConstOf ``Int then
        if a.isAppOf ``BitVec.toInt && b.isAppOf ``BitVec.toInt then return ← viaEq e (← mkAppM ``tint_eq #[a.appArg!, b.appArg!])
      if t.isAppOfArity ``Option 1 then
        -- a value that may be missing
        match a.getAppFnArgs, b.getAppFnArgs with
        | (``ite, #[_, p, inst, x, y]), _ => return ← viaEq e (← mkAppOptM ``ite_eq_left_side #[none, some p, some inst, some x, some y, some b])
        | _, (``ite, _) => return ← viaEq e (← mkAppOptM ``eq_comm' #[none, some a, some b])
        | (``Option.none, _), (``Option.none, _) => return ← viaEq e (← mkAppM ``eq_self #[a])
        | (``Option.some, #[_, x]), (``Option.none, _) => return ← viaEq e (← mkAppM ``some_none #[x])
        | (``Option.none, _), (``Option.some, #[_, x]) => return ← viaEq e (← mkAppM ``none_some #[x])
        | (``Option.some, #[_, x]), (``Option.some, #[_, y]) => return ← viaEq e (← mkAppM ``Option.some.injEq #[x, y])
        | _, _ => throwError "equation {e}"
      unless t.isConstOf ``Bool do throwError "equation {e}"
      if b.isConstOf ``false then return ← viaEq e (← mkAppM ``eq_ff #[a])
      unless b.isConstOf ``true do return ← viaEq e (← mkAppM ``bool_eq #[a, b])
      match a.getAppFnArgs with
      | (``Bool.true, _) => same' e (mkConst ``True) (← mkDecideProof (← mkEq e (mkConst ``True)))
      | (``Bool.false, _) => same' e (mkConst ``False) (← mkDecideProof (← mkEq e (mkConst ``False)))
      | (``Bool.and, #[x, y]) => viaEq e (mkApp2 (mkConst ``and_tt) x y)
      | (``Bool.or, #[x, y]) => viaEq e (mkApp2 (mkConst ``or_tt) x y)
      | (``Bool.not, #[x]) => viaEq e (mkApp (mkConst ``not_tt) x)
      | (``Bool.xor, #[x, y]) => viaEq e (mkApp2 (mkConst ``xor_tt) x y)
      | (``Decidable.decide, #[p, inst]) => viaEq e (mkApp2 (mkConst ``dec_tt) p inst)
      | (``BEq.beq, #[_, _, x, y]) => viaEq e (← mkAppM ``beq_tt #[x, y])
      | (``bne, #[_, _, x, y]) => viaEq e (← mkAppM ``bne_tt #[x, y])
      | (``ite, #[_, p, inst, x, y]) => viaEq e (mkApp4 (mkConst ``ite_tt) p inst x y)
      | (``cond, #[_, c, x, y]) => viaEq e (← mkAppM ``congrArg #[← withLocalDeclD `b (mkConst ``Bool) fun b => do mkLambdaFVars #[b] (← mkEq b (mkConst ``true)), ← mkAppM ``cond_ite #[c, x, y]])
      | (``BitVec.msb, #[_, x]) => viaEq e (← mkAppM ``msb_true #[x])
      | (``BitVec.getLsbD, #[_, x, i]) => viaEq e (← mkAppM ``bit_true #[x, i])
      | (``Nat.testBit, #[x, i]) => viaEq e (← mkAppM ``test_tt #[x, i])
      | (``BitVec.ult, #[_, x, y]) => viaEq e (← mkAppM ``ult_true #[x, y])
      | (``BitVec.ule, #[_, x, y]) => viaEq e (← mkAppM ``ule_true #[x, y])
      | (``BitVec.slt, #[_, x, y]) => viaEq e (← mkAppM ``slt_tt #[x, y])
      | (``BitVec.sle, #[_, x, y]) => viaEq e (← mkAppM ``sle_tt #[x, y])
      | _ =>
        let some a' ← tStep? a | throwError "condition {e}"
        same e (mkApp3 e.getAppFn (mkConst ``Bool) a' b)
    | _ =>
      let some e' ← tStep? e | throwError "proposition {e}"
      same e e'
  same' (e e' h : Expr) : TM Nat := do
    let r ← rProp e'
    TM.push { k := .cast h, args := #[r], e, prop := true }
end

/-- Value of a node: tables, the same as an expression, the proof. -/
structure TVal where
  l : List Nat := []
  le : Expr
  h : Expr
  deriving Inhabited

def listE (l : List Nat) : Expr :=
  l.foldr (fun n e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit n) e) (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
def tRfl : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)

def trimL (l : List Nat) : List Nat := (l.reverse.dropWhile (· == 0)).reverse

/-- Proof of `P` from its truth table over at most `maxBits` input bits. `hyps` are proofs of facts that may be used.
With `free` the facts may bring inputs of their own. `narrow e` gives a bound `e < 2 ^ k` that is better than the width. -/
partial def truthProve (P : Expr) (hyps : Array Expr) (narrow : Expr → MetaM (Option (Nat × Expr)) := fun _ => return none) (maxBits : Nat := 20)
    (free : Bool := false) : MetaM (Option Expr) := do
  try core P hyps narrow maxBits free catch ex => do
    cmLog fun _ => return s!"tt: {← ex.toMessageData.toString}"
    return none
where
 core (P : Expr) (hyps : Array Expr) (narrow : Expr → MetaM (Option (Nat × Expr))) (maxBits : Nat) (free : Bool) : MetaM (Option Expr) := do
  let trace := (← IO.getEnv "CMTT").isSome
  let act : TM (Nat × Array (Nat × Expr)) := do
    let g ← rProp P
    modify fun s => { s with fixed := !free }
    let mut hs := #[]
    for h in hyps do
      let saved ← get
      try hs := hs.push (← rProp (← instantiateMVars (← inferType h)), h) catch _ => set saved
    return (g, hs)
  let r ← try some <$> act.run { narrow, limit := maxBits, prove := fun p => do
    if maxBits ≤ 16 then return none
    if let some h ← truthProve p #[] narrow 16 then return some h
    -- with the facts about the same inputs
    let vs := (collectFVars {} (← instantiateMVars p)).fvarSet
    let near ← hyps.filterM fun h => do
      let ws := (collectFVars {} (← instantiateMVars (← inferType h))).fvarIds
      return ws.size > 0 && ws.all vs.contains
    if near.isEmpty then return none else truthProve p near narrow 16 } catch ex => do
    cmLog fun _ => return s!"tt: {← ex.toMessageData.toString}"
    pure none
  let some ((g, hs), st) := r | return none
  let N := st.bits
  cmLog fun _ => return s!"tt: bits {N}, nodes {st.nodes.size}, facts {hs.size}"
  let M := maskT N
  let mE := mkRawNatLit M
  let nE := mkRawNatLit N
  let natTy := mkConst ``Nat
  let mut off := 0
  let mut offs := #[]
  for a in st.atoms do offs := offs.push off; off := off + a.w
  let twoPow (k : Nat) : MetaM Expr := mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]
  let exv ← withLocalDeclD `a natTy fun a => do
    let hMty ← mkEq (mkApp2 (mkConst ``Nat.testBit) mE a) (mkConst ``true)
    withLocalDeclD `hM hMty fun hM => do
    withLocalDeclD `hN (← mkAppM ``LT.lt #[a, ← twoPow N]) fun hN => do
    let decls ← (st.atoms.zip offs).mapM fun (at_, o) => do
      let ty ← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[a, ← twoPow o], ← twoPow at_.w]) at_.e
      return (`h, fun _ => pure ty)
    withLocalDeclsD decls fun has => do
      let mut vals : Array TVal := #[]
      let tab (n : Nat) : List Nat × Expr := ([n], mkRawNatLit n)
      -- only nodes that are needed
      let mut need : Std.HashSet Nat := {g}
      for (h, _) in hs do need := need.insert h
      for i in (List.range st.nodes.size).reverse do
        if need.contains i then for j in st.nodes[i]!.args do need := need.insert j
      for i in [0:st.nodes.size] do
        if !need.contains i then vals := vals.push { le := mE, h := mE }; continue
        let n := st.nodes[i]!
        let v (j : Nat) : TVal := vals[n.args[j]!]!
        let x (j : Nat) : Expr := st.nodes[n.args[j]!]!.e
        let bin (nm : Name) (l : List Nat) (withM : Bool) : TVal :=
          let le := listE l
          let base := if withM then #[a, mE] else #[a]
          let h := mkAppN (mkConst nm) (base ++ #[(v 0).le, (v 1).le, le, x 0, x 1] ++ (if withM then #[hM] else #[]) ++ #[(v 0).h, (v 1).h, tRfl])
          { l, le, h }
        let r : TVal ← (fun (x : MetaM TVal) => x) <| do match n.k with
          | .lit k =>
            let w := if k == 0 then 0 else k.log2 + 1
            let l := litL M w k; let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.lit) #[a, mE, le, n.e, hM, mkRawNatLit w, tRfl, tRfl] }
          | .atom j =>
            let l := varL N offs[j]! st.atoms[j]!.w; let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.var) #[a, le, n.e, mkRawNatLit st.atoms[j]!.w, nE, mkRawNatLit offs[j]!, hN, has[j]!, tRfl, tRfl] }
          | .add => pure (bin ``TV.add (trimAdd (addL 0 (v 0).l (v 1).l)) false)
          | .mul => pure (bin ``TV.mul (mulL (v 0).l (v 1).l) false)
          | .and => pure (bin ``TV.and (andL (v 0).l (v 1).l) false)
          | .or => pure (bin ``TV.or (orL (v 0).l (v 1).l) false)
          | .xor => pure (bin ``TV.xor (xorL (v 0).l (v 1).l) false)
          | .shl => pure (bin ``TV.shl (shlL (v 0).l 1 M (v 1).l) true)
          | .shr => pure (bin ``TV.shr (shrL (v 0).l 1 M (v 1).l) true)
          | .sub =>
            let k := max (v 0).l.length (v 1).l.length
            let l := maskL (Nat.xor M (ltL M 0 (v 0).l (v 1).l)) ((addL M (v 0).l (notL M k (v 1).l)).take k)
            let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.sub) #[a, mE, (v 0).le, (v 1).le, le, x 0, x 1, hM, mkRawNatLit k, (v 0).h, (v 1).h, tRfl, tRfl] }
          | .ite =>
            let l := muxL M (v 0).l.head! (v 1).l (v 2).l; let le := listE l
            let inst := n.e.getAppArgs[2]!
            pure { l, le, h := mkAppN (mkConst ``TV.ite) #[a, mE, (v 1).le, (v 2).le, le, x 1, x 2, (v 0).le, x 0, inst, hM, (v 0).h, (v 1).h, (v 2).h, tRfl] }
          | .mod k =>
            let l := (v 0).l.take k; let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.mod) #[a, (v 0).le, le, x 0, n.e.appArg!, mkRawNatLit k, (v 0).h, tRfl, tRfl] }
          | .div k =>
            let l := (v 0).l.drop k; let le := listE l
            pure { l, le, h := mkAppN (mkConst ``TV.div) #[a, (v 0).le, le, x 0, n.e.appArg!, mkRawNatLit k, (v 0).h, tRfl, tRfl] }
          | .tab f _ _ _ _ =>
            let X := trimL (v 0).l; let k := X.length
            let low := (X.takeWhile (· == 0)).length
            if k - low > 12 then throwError "table index of {k} bits"
            let XE := listE X
            let hx := mkAppN (mkConst ``TV.trim) #[a, x 0, (v 0).le, XE, mkRawNatLit k, (v 0).h, tRfl, tRfl]
            if low > 0 && low < k then
              let m := mkRawNatLit (2 ^ low)
              let mul (y : Expr) := mkApp2 (mkConst ``Nat.mul) y m
              let X' := X.drop low; let XE' := listE X'
              let x' ← mkAppM ``HDiv.hDiv #[x 0, m]
              let hx' := mkAppN (mkConst ``TV.div) #[a, XE, XE', x 0, m, mkRawNatLit low, hx, tRfl, tRfl]
              let c ← tabOf a mE hM (mkLambda `y .default natTy (mkApp f (mul (.bvar 0))).headBeta) X' x' XE' hx'
              return ← pure { c with h := mkAppN (mkConst ``TV.tabLow) #[a, x 0, m, XE, c.le, f, mkRawNatLit low, hx, tRfl, tRfl, c.h] }
            tabOf a mE hM f X (x 0) XE hx
          | .cast h =>
            let c := v 0
            if n.prop then pure { c with h := mkAppN (mkConst ``TP.cast) #[a, c.le, x 0, n.e, c.h, h] }
            else pure { c with h := mkAppN (mkConst ``TV.cast) #[a, c.le, x 0, n.e, c.h, h] }
          | .same => pure { v 0 with h := mkExpectedPropHint (v 0).h (mkApp3 (mkConst (if n.prop then ``TP else ``TV)) a (v 0).le n.e) }
          | .ptrue => pure { l := [M], le := mE, h := mkAppN (mkConst ``TP.tt) #[a, mE, hM] }
          | .pfalse => pure { l := [0], le := mkRawNatLit 0, h := mkApp (mkConst ``TP.ff) a }
          | .peq => let (l, le) := tab (Nat.xor M (neL (v 0).l (v 1).l)); pure (cmp ``TP.eq a mE hM l le (v 0) (v 1) (x 0) (x 1))
          | .plt => let (l, le) := tab (ltL M 0 (v 0).l (v 1).l); pure (cmp ``TP.lt a mE hM l le (v 0) (v 1) (x 0) (x 1))
          | .ple => let (l, le) := tab (Nat.xor M (ltL M 0 (v 1).l (v 0).l)); pure (cmp ``TP.le a mE hM l le (v 0) (v 1) (x 0) (x 1))
          | .pnot =>
            let (l, le) := tab (Nat.xor M (v 0).l.head!)
            pure { l, le, h := mkAppN (mkConst ``TP.not) #[a, mE, le, (v 0).le, x 0, hM, (v 0).h, tRfl] }
          | .pand => let (l, le) := tab (Nat.land (v 0).l.head! (v 1).l.head!); pure { l, le, h := mkAppN (mkConst ``TP.and) #[a, le, (v 0).le, (v 1).le, x 0, x 1, (v 0).h, (v 1).h, tRfl] }
          | .por => let (l, le) := tab (Nat.lor (v 0).l.head! (v 1).l.head!); pure { l, le, h := mkAppN (mkConst ``TP.or) #[a, le, (v 0).le, (v 1).le, x 0, x 1, (v 0).h, (v 1).h, tRfl] }
          | .pimp => let (l, le) := tab (Nat.lor (Nat.xor M (v 0).l.head!) (v 1).l.head!); pure { l, le, h := mkAppN (mkConst ``TP.imp) #[a, mE, le, (v 0).le, (v 1).le, x 0, x 1, hM, (v 0).h, (v 1).h, tRfl] }
          | .piff => let (l, le) := tab (Nat.xor M (Nat.xor (v 0).l.head! (v 1).l.head!)); pure { l, le, h := mkAppN (mkConst ``TP.iff) #[a, mE, le, (v 0).le, (v 1).le, x 0, x 1, hM, (v 0).h, (v 1).h, tRfl] }
        vals := vals.push r
      -- facts
      let mut cur := vals[g]!; let mut p := P
      let mut used := #[]
      if cur.l.head! != M then
        for (hi, h) in hs do
          let t := vals[hi]!
          if t.l.head! == M then continue
          let l := Nat.lor (Nat.xor M t.l.head!) cur.l.head!
          let le := mkRawNatLit l
          let q ← instantiateMVars (← inferType h)
          cur := { l := [l], le, h := mkAppN (mkConst ``TP.imp) #[a, mE, le, t.le, cur.le, q, p, hM, t.h, cur.h, tRfl] }
          p := mkForall `h .default q p
          used := used.push h
      if cur.l.head! != M then
        if trace then
          let bad := Nat.xor M cur.l.head!
          let i := bad.log2
          let mut s := s!"tt: false for"
          for (at_, o) in st.atoms.zip offs do s := s ++ s!" {← ppExpr at_.e} = {i >>> o % 2 ^ at_.w}"
          let s2 := s; cmLog fun _ => return s2
        return none
      let r := mkAppN (mkConst ``TP.get) #[a, mE, cur.le, p, hM, cur.h, tRfl]
      let r := mkAppN r used.reverse
      return some (← mkLambdaFVars (#[a, hM, hN] ++ has) r)
  let some body := exv | return none
  -- the assignment
  let mut aE := mkRawNatLit 0
  let mut hlt ← mkAppM ``Nat.lt_of_lt_of_le #[← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit 0, mkNatLit 1]), ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit 1, ← twoPow 0])]
  let mut n := 0
  let mut hsA : Array Expr := #[]
  for at_ in st.atoms.reverse do
    let w := mkNatLit at_.w
    let r := aE
    hsA := #[mkAppN (mkConst ``pack_head) #[at_.e, r, w, at_.h]] ++ (← hsA.mapIdxM fun _ h => mkAppM ``pack_tail #[at_.h, h] >>= fun f => pure f)
    hlt := mkAppN (mkConst ``pack_lt) #[at_.e, r, w, mkNatLit n, at_.h, hlt]
    n := n + at_.w
    aE := ← mkAppM ``HAdd.hAdd #[at_.e, ← mkAppM ``HMul.hMul #[← twoPow at_.w, r]]
  let hltA := mkExpectedPropHint hlt (← mkAppM ``LT.lt #[aE, ← twoPow N])
  let hM ← mkAppM ``maskT_bit #[hltA]
  let hM := mkExpectedPropHint hM (← mkEq (mkApp2 (mkConst ``Nat.testBit) mE aE) (mkConst ``true))
  let hsB ← (hsA.zip (st.atoms.zip offs)).mapM fun (h, at_, o) => do
    return mkExpectedPropHint h (← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[aE, ← twoPow o], ← twoPow at_.w]) at_.e)
  return some (← shareTables (mkAppN body (#[aE, hM, hltA] ++ hsB)))
 trimAdd (l : List Nat) := l
 /-- `f x` where the tables `X` stand for `x`. -/
 tabOf (a mE hM f : Expr) (X : List Nat) (x XE hx : Expr) : MetaM TVal := do
    let k := X.length
    let mut vs := #[]
    for j in [0:2 ^ k] do
      let some n ← closedNat? (mkApp f (mkRawNatLit j)).headBeta | throwError "table entry"
      vs := vs.push n
    let w := vs.foldl (fun w n => max w (if n == 0 then 0 else n.log2 + 1)) 1
    let natTy := mkConst ``Nat
    let M := mE.rawNatLit?.get!
    let P := vs.foldr (fun n p => n + p * 2 ^ w) 0
    -- entries from one packed number
    let vl := vs.toList
    let base := vs[0]!
    let rows := (List.range k).map fun j => Nat.xor base vs[2 ^ j]!
    if k > 2 && (List.range (2 ^ k)).all fun i => linTab base rows i == vs[i]! then
      let _ := vl
      let l := linL M w (litL M w base) rows X; let le := listE l
      return ← pure { l, le, h := mkAppN (mkConst ``TV.tabLin) #[a, mE, x, mkRawNatLit w, XE, le, hM, hx, f, mkRawNatLit k, mkRawNatLit base, listE rows, tRfl, tRfl, tRfl] }
    let getN (i : Nat) := (P >>> (w * i)) % 2 ^ w
    let get := mkLambda `i .default natTy (mkApp2 (mkConst ``Nat.mod) (mkApp2 (mkConst ``Nat.shiftRight) (mkRawNatLit P) (mkApp2 (mkConst ``Nat.mul) (mkRawNatLit w) (.bvar 0))) (mkRawNatLit (2 ^ w)))
    let l := tabL M w getN X.reverse 0; let le := listE l
    pure { l, le, h := mkAppN (mkConst ``TV.tab) #[a, mE, XE, le, x, mkRawNatLit w, get, hM, hx, f, mkRawNatLit k, tRfl, tRfl, tRfl] }
 cmp (nm : Name) (a mE hM : Expr) (l : List Nat) (le : Expr) (v0 v1 : TVal) (x0 x1 : Expr) : TVal :=
    { l, le, h := mkAppN (mkConst nm) #[a, mE, v0.le, v1.le, x0, x1, le, hM, v0.h, v1.h, tRfl] }

/-- As `truthProve`, for a few more input bits: the high bits of the word `x` are fixed, one theorem per value. -/
def truthSplit (P : Expr) (x : Expr) (s : Nat) : MetaM (Option Expr) := do
  let some w ← isBV? (← inferType x) | return none
  if s ≥ w then return none
  let v := w - s
  let vTy := mkApp (mkConst ``BitVec) (mkNatLit v)
  let hw ← mkExpectedTypeHint (← mkEqRefl (mkNatLit w)) (← mkEq (mkNatLit w) (← mkAppM ``HAdd.hAdd #[mkNatLit s, mkNatLit v]))
  let Pf ← mkLambdaFVars #[x] P
  let at_ (k y : Expr) : MetaM Expr := mkAppM ``HAppend.hAppend #[mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit s) k, y]
  let Q ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    mkLambdaFVars #[k] (← withLocalDeclD `y vTy fun y => do mkForallFVars #[y] (mkApp Pf (← at_ k y)).headBeta)
  let mut h := mkApp (mkConst ``all_none) Q
  for k in [0:2 ^ s] do
    let some hk ← withLocalDeclD `y vTy fun y => do
        let p := (mkApp Pf (← at_ (mkNatLit k) y)).headBeta
        let some r ← truthProve p #[] | return none
        let ty ← mkForallFVars #[y] p
        return some (← mkAuxTheorem ty (← mkLambdaFVars #[y] r) (zetaDelta := true)) | return none
    h := mkAppN (mkConst ``all_more) #[Q, mkNatLit k, h, hk]
  return some (mkAppN (mkConst ``split_high') #[mkNatLit w, mkNatLit v, mkNatLit s, hw, Pf, h, x])

open Lean Elab Tactic in
/-- Closes a goal about few input bits. For tests. -/
elab "truth" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let hyps := (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail then a else a.push d.toExpr
    let hyps ← hyps.filterM fun h => do isProp (← inferType h)
    let some h ← truthProve (← instantiateMVars (← g.getType)) hyps | throwError "truth"
    let h ← mkAuxTheorem (← g.getType) h (zetaDelta := true)
    g.assign h
    replaceMainGoal []
end CortexM.Prove
