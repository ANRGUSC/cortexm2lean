import Lean
import Std.Data.HashMap
/-! What the words of a repeated computation are, found by computing them on made-up inputs. Nothing here knows the machine.

A loop that repeats a computation on its own results, until a test on the data lets it go, has terms that grow with every round, on the
side of the code and on the side of the contract. The two sides are written differently, so no normal form compares them at that depth. But
they are the same numbers: both are computed on a few inputs, and terms with equal values are a guess for one equation about one round, which
is then proved (`Rounds.lean`). The method is that of `ContractRounds.lean` in RV2Lean. -/
namespace CortexM.Prove
open Lean Meta

/-! A word operation on two numbers of 64 bits that are given by their halves. -/
theorem halves_mod {a b : Nat} (h : a < 4294967296) : (a + 4294967296 * b) % 2 ^ 32 = a := by omega
theorem halves_div {a b : Nat} (h : a < 4294967296) : (a + 4294967296 * b) / 2 ^ 32 = b := by omega
theorem both_xor {a b c d : BitVec 32} : (a.toNat + 4294967296 * b.toNat) ^^^ (c.toNat + 4294967296 * d.toNat) =
    (a ^^^ c).toNat + 4294967296 * (b ^^^ d).toNat := by
  have h := Nat.mod_add_div ((a.toNat + 4294967296 * b.toNat) ^^^ (c.toNat + 4294967296 * d.toNat)) (2 ^ 32)
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, halves_mod a.isLt, halves_mod c.isLt, halves_div a.isLt, halves_div c.isLt] at h
  rw [BitVec.toNat_xor, BitVec.toNat_xor]; exact h.symm
theorem both_and {a b c d : BitVec 32} : (a.toNat + 4294967296 * b.toNat) &&& (c.toNat + 4294967296 * d.toNat) =
    (a &&& c).toNat + 4294967296 * (b &&& d).toNat := by
  have h := Nat.mod_add_div ((a.toNat + 4294967296 * b.toNat) &&& (c.toNat + 4294967296 * d.toNat)) (2 ^ 32)
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, halves_mod a.isLt, halves_mod c.isLt, halves_div a.isLt, halves_div c.isLt] at h
  rw [BitVec.toNat_and, BitVec.toNat_and]; exact h.symm
theorem both_or {a b c d : BitVec 32} : (a.toNat + 4294967296 * b.toNat) ||| (c.toNat + 4294967296 * d.toNat) =
    (a ||| c).toNat + 4294967296 * (b ||| d).toNat := by
  have h := Nat.mod_add_div ((a.toNat + 4294967296 * b.toNat) ||| (c.toNat + 4294967296 * d.toNat)) (2 ^ 32)
  rw [Nat.or_mod_two_pow, Nat.or_div_two_pow, halves_mod a.isLt, halves_mod c.isLt, halves_div a.isLt, halves_div c.isLt] at h
  rw [BitVec.toNat_or, BitVec.toNat_or]; exact h.symm
theorem lowHalf_xor {a b c d : BitVec 32} : ((a.toNat + 4294967296 * b.toNat) ^^^ (c.toNat + 4294967296 * d.toNat)) % 4294967296 = (a ^^^ c).toNat := by
  rw [both_xor]; exact halves_mod (BitVec.isLt _)
theorem lowHalf_and {a b c d : BitVec 32} : ((a.toNat + 4294967296 * b.toNat) &&& (c.toNat + 4294967296 * d.toNat)) % 4294967296 = (a &&& c).toNat := by
  rw [both_and]; exact halves_mod (BitVec.isLt _)
theorem lowHalf_or {a b c d : BitVec 32} : ((a.toNat + 4294967296 * b.toNat) ||| (c.toNat + 4294967296 * d.toNat)) % 4294967296 = (a ||| c).toNat := by
  rw [both_or]; exact halves_mod (BitVec.isLt _)
/-- The end of one word and the start of another in one: a double word that is shifted right. -/
theorem funnel {a b : BitVec 32} {j k : Nat} (h : j + k = 32) : a >>> j ||| b <<< k = a >>> j + b <<< k := by
  symm; apply BitVec.add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases h1 : i < k
  · simp [h1]
  · rw [BitVec.getLsbD_of_ge a _ (by omega)]; simp
theorem funnel' {a b : BitVec 32} {j k : Nat} (h : j + k = 32) : b <<< k ||| a >>> j = a >>> j + b <<< k := by
  rw [BitVec.or_comm]; exact funnel h
/-- The same as the shift right with the carry from the word above. -/
theorem funnel1 {a b : BitVec 32} : (BitVec.ofBool (b.getLsbD 0) ++ a.extractLsb' 1 31 : BitVec 32) = a >>> 1 + b <<< 31 := by
  rw [← funnel (by decide)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofBool, hi]
  by_cases h : i < 31
  · simp [h]
  · obtain rfl : i = 31 := by omega
    simp
/-- A number from its two halves. -/
theorem of_halves {t a b : Nat} (h : t % 4294967296 = a) (h' : t / 4294967296 = b) : t = a + 4294967296 * b := by omega
theorem pair_congr {a a' b b' : BitVec 32} (h : a = a') (h' : b = b') : a.toNat + 4294967296 * b.toNat = a'.toNat + 4294967296 * b'.toNat := by rw [h, h']
/-- What holds for every value with an equation holds for its value. -/
theorem name_it {α : Type} (v : α) {P : α → Prop} (h : ∀ x, x = v → P x) : P v := h v rfl
theorem case_yes {α : Sort u} {c : Prop} {d : Decidable c} (a b : α) (h : c = True) : (if c then a else b) = a := by subst h; simp
theorem case_no {α : Sort u} {c : Prop} {d : Decidable c} (a b : α) (h : c = False) : (if c then a else b) = b := by subst h; simp

theorem or_yes {a b : Bool} (h : (a = true) = True) : (a || b) = true := by
  have : a = true := by rw [h]; trivial
  simp [this]
theorem or_no {a b : Bool} (h : (a = true) = False) : (a || b) = b := by
  cases a with
  | false => rfl
  | true => simp at h
theorem ite_pair {α β : Type} {c : Prop} [Decidable c] {a a' : α} {b b' : β} :
    (if c then (a, b) else (a', b')) = (if c then a else a', if c then b else b') := by split <;> rfl

/-- A borrow as a number. -/
theorem not_decide_toNat (p : Prop) [Decidable p] : (!decide p).toNat = if p then 0 else 1 := by by_cases h : p <;> simp [h]

theorem borrow_bit (p : Prop) [Decidable p] : BitVec.ofBool (!decide p) = if p then 0#1 else 1#1 := by by_cases h : p <;> simp [h]

namespace Rounds

/-- How many inputs are made up. A carry can be the same on a few of them by chance. -/
def samples : Nat := 8

/-- A made-up number of `w` bits for the unknown with this name, the same on every run. -/
def madeUp (name : Name) (w k : Nat) : Nat := Id.run do
  let mix (x : Nat) : Nat :=
    let x := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9 % 2 ^ 64
    let x := (x ^^^ (x >>> 27)) * 0x94D049BB133111EB % 2 ^ 64
    x ^^^ (x >>> 31)
  let h := (toString name.eraseMacroScopes).foldl (fun h c => mix (h + c.toNat + 0x9E3779B97F4A7C15)) 1469598103
  let mut v := 0
  for j in [0:w / 64 + 1] do v := v * 2 ^ 64 + mix (h + (k + 1) * 0x9E3779B97F4A7C15 + j * 0xD1B54A32D192ED03)
  return v % 2 ^ w

partial def width? (ty : Expr) : Option Nat :=
  if ty.isAppOfArity ``BitVec 1 then num ty.appArg!
  else if ty.isConst && ty.constName!.getString! == "Word" then some 32
  else if ty.isConst && ty.constName!.getString! == "Byte" then some 8 else none
where
  num (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit? <|> match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do return (← num a) + (← num b)
    | _ => none

abbrev Ev := StateRefT (Std.HashMap Expr (Option (Array Nat))) MetaM

def signed (w x : Nat) : Int := if 2 * x < 2 ^ w then (x : Int) else (x : Int) - (2 ^ w : Nat)
def unsigned (w : Nat) (x : Int) : Nat := (x % (2 ^ w : Nat)).toNat

/-- Made-up numbers of all sizes and of both signs, for tests that a number of `w` random bits passes only by luck. In every fourth input all unknowns
are equal, so that they cancel. -/
def mixed (name : Name) (w k : Nat) : Nat :=
  let name := if k % 4 == 0 then `x else name
  let r := madeUp name 64 (k + samples)
  let x := madeUp name w (k + samples) >>> (r / 2 ^ 32 % (w + 1))
  if r % 2 == 0 then x else (2 ^ w - x) % 2 ^ w

/-- The values of a term on the made-up inputs, if every part of it is understood: of a number, of a word as a number, and of a truth value or
a proposition as 0 or 1. What has values already is in the state. -/
partial def value (e : Expr) (n : Nat := samples) (make : Name → Nat → Nat → Nat := madeUp) : Ev (Option (Array Nat)) := do
  if let some k := e.nat? <|> e.rawNatLit? then return some (.replicate n k)
  if let some r := (← get)[e]? then return r
  if e.hasLooseBVars then return none
  let r ← go e
  modify (·.insert e r)
  return r
where
  one (e : Expr) (f : Nat → Nat) : Ev (Option (Array Nat)) := do return (← value e n make).map (·.map f)
  two (a b : Expr) (f : Nat → Nat → Nat) : Ev (Option (Array Nat)) := do
    let some x ← value a n make | return none
    let some y ← value b n make | return none
    return some (x.zipWith f y)
  bit (b : Bool) : Nat := if b then 1 else 0
  go (e : Expr) : Ev (Option (Array Nat)) := do
    if let .mdata _ e := e then return ← value e n make
    if e.isFVar then
      let some w := width? (← instantiateMVars (← inferType e)) | return none
      let d ← e.fvarId!.getDecl
      -- the names of computed values are all alike
      let x := Name.num d.userName.eraseMacroScopes d.index
      return some ((Array.range n).map (make x w))
    let some c := e.getAppFn.constName? | return none
    let a := e.getAppArgs
    -- the operations that numbers and words share: the width of a word, or none for numbers
    let ty? := if a.size == 6 then some a[2]! else if a.size == 3 || a.size == 4 then some a[0]! else none
    let isNat := ty?.any (·.isConstOf ``Nat)
    let w? := ty?.bind width?
    let cut (n : Nat) : Nat := match w? with | some w => n % 2 ^ w | none => n
    let known := isNat || w?.isSome
    let arith (f : Nat → Nat → Nat) : Ev (Option (Array Nat)) := do
      unless known && a.size == 6 do return none
      return (← two a[4]! a[5]! f).map (·.map cut)
    let comp (f : Nat → Nat → Bool) : Ev (Option (Array Nat)) := do
      unless known && a.size == 4 do return none
      two a[2]! a[3]! fun x y => bit (f x y)
    match c, a.size with
    | ``True, 0 | ``Bool.true, 0 => return some (.replicate n 1)
    | ``False, 0 | ``Bool.false, 0 => return some (.replicate n 0)
    | ``HAdd.hAdd, _ => arith (· + ·)
    | ``HMul.hMul, _ => arith (· * ·)
    | ``HSub.hSub, _ => match w? with
      | some w => arith fun x y => x + (2 ^ w - y % 2 ^ w)
      | none => arith (· - ·)
    | ``HDiv.hDiv, _ => arith (· / ·)
    | ``HMod.hMod, _ => arith (· % ·)
    | ``HXor.hXor, _ => arith (· ^^^ ·)
    | ``HAnd.hAnd, _ => arith (· &&& ·)
    | ``HOr.hOr, _ => arith (· ||| ·)
    | ``HPow.hPow, _ => if isNat then arith fun x y => if y ≤ 512 then x ^ y else 0 else return none
    | ``HShiftRight.hShiftRight, _ => arith fun x y => if y ≤ 4096 then x >>> y else 0
    | ``HShiftLeft.hShiftLeft, _ => arith fun x y => if y ≤ 4096 then x <<< y else 0
    | ``HAppend.hAppend, 6 =>
      let some k := width? a[1]! | return none
      two a[4]! a[5]! fun x y => x * 2 ^ k + y
    | ``Neg.neg, 3 => let some w := w? | return none
                      one a[2]! fun x => (2 ^ w - x) % 2 ^ w
    | ``Complement.complement, 3 => let some w := w? | return none
                                    one a[2]! fun x => 2 ^ w - 1 - x
    | ``BitVec.ofNat, 2 => let some w := width?.num a[0]! | return none
                           one a[1]! (· % 2 ^ w)
    | ``BitVec.toNat, 2 => value a[1]! n make
    | ``BitVec.setWidth, 3 => let some w := width?.num a[1]! | return none
                              one a[2]! (· % 2 ^ w)
    | ``BitVec.signExtend, 3 =>
      let (some v, some w) := (width?.num a[0]!, width?.num a[1]!) | return none
      one a[2]! fun x => unsigned w (signed v x)
    | ``BitVec.extractLsb', 4 =>
      let (some s, some l) := (width?.num a[1]!, width?.num a[2]!) | return none
      one a[3]! fun x => (x >>> s) % 2 ^ l
    | ``BitVec.sshiftRight, 3 => let some w := width?.num a[0]! | return none
                                 two a[1]! a[2]! fun x k => unsigned w (signed w x >>> (min k 128))
    | ``BitVec.rotateRight, 3 => let some w := width?.num a[0]! | return none
                                 two a[1]! a[2]! fun x k => let k := k % w; (x >>> k) ||| (x * 2 ^ (w - k)) % 2 ^ w
    | ``BitVec.ofBool, 1 | ``Bool.toNat, 1 => value a[0]! n make
    | ``Decidable.decide, 2 => value a[0]! n make
    | ``BitVec.getLsbD, 3 => two a[1]! a[2]! fun x i => x >>> (min i 4096) % 2
    | ``BitVec.msb, 2 => let some w := width?.num a[0]! | return none
                         one a[1]! fun x => bit (2 ^ w ≤ 2 * x)
    | ``BitVec.slt, 3 => let some w := width?.num a[0]! | return none
                         two a[1]! a[2]! fun x y => bit (signed w x < signed w y)
    | ``BitVec.sle, 3 => let some w := width?.num a[0]! | return none
                         two a[1]! a[2]! fun x y => bit (signed w x ≤ signed w y)
    | ``BitVec.ult, 3 => two a[1]! a[2]! fun x y => bit (x < y)
    | ``BitVec.ule, 3 => two a[1]! a[2]! fun x y => bit (x ≤ y)
    | ``Bool.not, 1 | ``Not, 1 => one a[0]! (1 - ·)
    | ``Bool.and, 2 | ``And, 2 => two a[0]! a[1]! (· * ·)
    | ``Bool.or, 2 | ``Or, 2 => two a[0]! a[1]! (· ||| ·)
    | ``Eq, 3 => two a[1]! a[2]! fun x y => bit (x == y)
    | ``Ne, 3 => two a[1]! a[2]! fun x y => bit (x != y)
    | ``BEq.beq, 4 => two a[2]! a[3]! fun x y => bit (x == y)
    | ``LT.lt, _ => comp (· < ·)
    | ``LE.le, _ => comp (· ≤ ·)
    | ``GT.gt, _ => comp (· > ·)
    | ``GE.ge, _ => comp (· ≥ ·)
    | ``ite, 5 =>
      let some b ← value a[1]! n make | return none
      let some x ← value a[3]! n make | return none
      let some y ← value a[4]! n make | return none
      return some ((Array.range n).map fun k => if b[k]! == 1 then x[k]! else y[k]!)
    | c, _ =>
      -- a number that is read from a list of bytes
      if a.size == 1 && c.getString! == "le" then
        let mut l := a[0]!
        let mut out := Array.replicate n 0
        let mut p := 1
        while l.isAppOfArity ``List.cons 3 do
          let some x ← value l.appFn!.appArg! n make | return none
          out := out.zipWith (fun o x => o + p * x) x
          p := 256 * p; l := l.appArg!
        if l.isAppOf ``List.nil then return some out
      return none

/-- All terms inside `e` without bound variables that meet `p`, each once, the smaller ones first. -/
def subterms (e : Expr) (p : Expr → Bool) : Array Expr := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut out : Array Expr := #[]
  let mut todo := #[e]
  while !todo.isEmpty do
    let x := todo.back!; todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    if !x.hasLooseBVars && p x then out := out.push x
    match x with
    | .app f a => todo := (todo.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | _ => pure ()
  return out.qsort fun a b => a.approxDepth < b.approxDepth

/-- A number that is computed with the operations of numbers, or read from a list of bytes. -/
def isNumber (e : Expr) : Bool :=
  let a := e.getAppArgs
  match e.getAppFn.constName? with
  | some c =>
    if a.size == 6 then a[2]!.isConstOf ``Nat && e.nat?.isNone && e.hasFVar &&
      [``HAdd.hAdd, ``HMul.hMul, ``HMod.hMod, ``HDiv.hDiv, ``HXor.hXor, ``HAnd.hAnd, ``HOr.hOr, ``HSub.hSub, ``HShiftRight.hShiftRight, ``HShiftLeft.hShiftLeft].contains c
    else if c == ``ite && a.size == 5 then a[0]!.isConstOf ``Nat && e.hasFVar
    else a.size == 1 && c.getString! == "le" && a[0]!.isAppOf ``List.cons
  | none => false

/-- A bound that a number, or a word as a number, has by its operations alone, as a guess without a proof. -/
partial def bound? (e : Expr) : Option Nat := do
  if let some n := e.nat? <|> e.rawNatLit? then return n
  let a := e.getAppArgs
  let lit (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?
  -- what fits into a word, if this is one
  let w? := if a.size == 6 || a.size == 5 then a[if a.size == 6 then 2 else 0]?.bind width? else none
  let fit (n : Nat) : Nat := match w? with | some w => if n < 2 ^ w then n else 2 ^ w - 1 | none => n
  let arg (x : Expr) : Option Nat := bound? x <|> w?.map (2 ^ · - 1)
  let two (f : Nat → Nat → Nat) : Option Nat := do return fit (f (← arg a[4]!) (← arg a[5]!))
  let ones (n : Nat) : Nat := if n == 0 then 0 else 2 ^ (n.log2 + 1) - 1
  match e.getAppFn.constName?, a.size with
  | some ``BitVec.toNat, 2 => return min ((bound? a[1]!).getD (2 ^ (← width?.num a[0]!) - 1)) (2 ^ (← width?.num a[0]!) - 1)
  | some ``BitVec.ofNat, 2 => return (← lit a[1]!) % 2 ^ (← width?.num a[0]!)
  | some ``BitVec.setWidth, 3 =>
    let top := 2 ^ (← width?.num a[1]!) - 1
    return min top ((bound? a[2]!).getD (2 ^ (← width?.num a[0]!) - 1))
  | some ``BitVec.extractLsb', 4 =>
    let top := 2 ^ (← width?.num a[2]!) - 1
    let n := (bound? a[3]!).getD (2 ^ (← width?.num a[0]!) - 1)
    return min top (n >>> (← lit a[1]!))
  | some ``HAppend.hAppend, 6 =>
    let k ← width? a[1]!
    return ((bound? a[4]!).getD (2 ^ (← width? a[0]!) - 1)) * 2 ^ k + (2 ^ k - 1)
  | some ``HAdd.hAdd, 6 => two (· + ·)
  | some ``HMul.hMul, 6 => two (· * ·)
  | some ``HSub.hSub, 6 => if w?.isSome then w?.map (2 ^ · - 1) else bound? a[4]!
  | some ``HDiv.hDiv, 6 => return (← bound? a[4]!) / (← lit a[5]!)
  | some ``HMod.hMod, 6 =>
    let k ← lit a[5]!
    return match bound? a[4]! with | some n => min n (k - 1) | none => k - 1
  | some ``HXor.hXor, 6 | some ``HOr.hOr, 6 => two fun x y => ones (max x y)
  | some ``HAnd.hAnd, 6 => two min
  | some ``HShiftRight.hShiftRight, 6 => return (← arg a[4]!) >>> (← lit a[5]!)
  | some ``HShiftLeft.hShiftLeft, 6 => return fit ((← arg a[4]!) <<< (← lit a[5]!))
  | some ``ite, 5 => return max (← bound? a[3]!) (← bound? a[4]!)
  | _, _ => if e.isFVar || w?.isNone then none else w?.map (2 ^ · - 1)

/-- The operations that a word is made of, counted up to `max`. Joining, cutting and widening count as none. -/
def ops (e : Expr) (max : Nat := 2) : Nat := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut n := 0
  let mut todo := #[e]
  while !todo.isEmpty && n < max do
    let x := todo.back!; todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    if x.isApp then
      let a := x.getAppArgs
      if let some c := x.getAppFn.constName? then
        if a.size == 6 && [``HAdd.hAdd, ``HMul.hMul, ``HMod.hMod, ``HDiv.hDiv, ``HXor.hXor, ``HAnd.hAnd, ``HOr.hOr, ``HSub.hSub, ``HShiftRight.hShiftRight, ``HShiftLeft.hShiftLeft].contains c
            || c == ``Neg.neg || c == ``Complement.complement || c == ``ite || c == ``BitVec.sshiftRight || c == ``BitVec.rotateRight then
          n := n + 1
      todo := todo ++ a
  return n

end Rounds
end CortexM.Prove
