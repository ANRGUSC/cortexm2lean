import CortexM.Prove.Values
/-!
Bits of words that are only moved around: shifts and rotations by constants, masks, fields, extensions, bytes and words put together, exclusive or.

`WE` describes such a word, `nb e j` computes where its bit `j` comes from: an exclusive or of input bits and constants. Two words with the
same bits are equal, and a word whose bits come from one place each has a normal form, a list of fields. The kernel evaluates `nb`.
-/
namespace CortexM.Prove

inductive WE where
  /-- input word `i` of width `w` -/
  | atom (i w : Nat)
  | lit (n w : Nat)
  | and (a b : WE)
  | or (a b : WE)
  | xor (a b : WE)
  | not (w : Nat) (a : WE)
  | shl (w k : Nat) (a : WE)
  | shr (k : Nat) (a : WE)
  | trunc (w : Nat) (a : WE)
  | ext (s l : Nat) (a : WE)
  /-- the low part `b` has width `m` -/
  | app (m : Nat) (a b : WE)
  | sext (w v : Nat) (a : WE)
  | asr (w k : Nat) (a : WE)
  | ror (w k : Nat) (a : WE)
  | rbit (w : Nat) (a : WE)

abbrev BEnv := List (Nat → Bool)
def BEnv.bit (ρ : BEnv) (i j : Nat) : Bool := (ρ.getD i fun _ => false) j

/-- Bit `j`. -/
def WE.bit (ρ : BEnv) : WE → Nat → Bool
  | .atom i w, j => decide (j < w) && ρ.bit i j
  | .lit n w, j => decide (j < w) && n.testBit j
  | .and a b, j => a.bit ρ j && b.bit ρ j
  | .or a b, j => a.bit ρ j || b.bit ρ j
  | .xor a b, j => a.bit ρ j ^^ b.bit ρ j
  | .not w a, j => decide (j < w) && !a.bit ρ j
  | .shl w k a, j => decide (j < w) && (decide (k ≤ j) && a.bit ρ (j - k))
  | .shr k a, j => a.bit ρ (k + j)
  | .trunc w a, j => decide (j < w) && a.bit ρ j
  | .ext s l a, j => decide (j < l) && a.bit ρ (s + j)
  | .app m a b, j => if j < m then b.bit ρ j else a.bit ρ (j - m)
  | .sext w v a, j => decide (j < v) && if j < w then a.bit ρ j else a.bit ρ (w - 1)
  | .asr w k a, j => decide (j < w) && if k + j < w then a.bit ρ (k + j) else a.bit ρ (w - 1)
  | .ror w k a, j => decide (j < w) && a.bit ρ ((k + j) % w)
  | .rbit w a, j => decide (j < w) && a.bit ρ (w - 1 - j)

/-- An exclusive or: 0 stands for `true`, `256 * i + j + 1` for bit `j` of input `i`. Sorted, nothing twice. -/
abbrev Bits := List Nat
def bv1 (ρ : BEnv) (c : Nat) : Bool := match c with | 0 => true | c + 1 => ρ.bit (c / 256) (c % 256)
def Bits.val (ρ : BEnv) : Bits → Bool
  | [] => false
  | c :: cs => bv1 ρ c ^^ Bits.val ρ cs
def xins (c : Nat) : Bits → Bits
  | [] => [c]
  | d :: ds => bif Nat.beq c d then ds else bif Nat.blt c d then c :: d :: ds else d :: xins c ds
def Bits.xor (a b : Bits) : Bits := a.foldr xins b
def beqL : Bits → Bits → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && beqL xs ys
  | _, _ => false
def Bits.and : Bits → Bits → Option Bits
  | [], _ => some []
  | [0], b => some b
  | a, [] => let _ := a; some []
  | a, [0] => some a
  | a, b => bif beqL a b then some a else none
def Bits.or : Bits → Bits → Option Bits
  | [], b => some b
  | [0], _ => some [0]
  | a, [] => some a
  | _, [0] => some [0]
  | a, b => bif beqL a b then some a else none

theorem beqL_eq : ∀ {a b}, beqL a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [beqL, Bool.and_eq_true, Nat.beq_eq] at h; rw [h.1, beqL_eq h.2]
theorem xins_val (ρ : BEnv) (c : Nat) : ∀ l, Bits.val ρ (xins c l) = (bv1 ρ c ^^ Bits.val ρ l)
  | [] => rfl
  | d :: ds => by
    simp only [xins]
    cases h : Nat.beq c d
    · cases Nat.blt c d
      · simp only [Bool.cond_false, Bits.val, xins_val ρ c ds]; cases bv1 ρ c <;> cases bv1 ρ d <;> cases Bits.val ρ ds <;> rfl
      · simp only [Bool.cond_false, Bool.cond_true, Bits.val]
    · rw [Nat.eq_of_beq_eq_true h]; simp only [Bool.cond_true, Bits.val]; cases bv1 ρ d <;> cases Bits.val ρ ds <;> rfl
theorem xor_val (ρ : BEnv) (a b : Bits) : Bits.val ρ (a.xor b) = (Bits.val ρ a ^^ Bits.val ρ b) := by
  induction a with
  | nil => simp [Bits.xor, Bits.val]
  | cons c cs ih =>
    simp only [Bits.xor, List.foldr_cons] at ih ⊢
    rw [xins_val, ih, Bits.val]; cases bv1 ρ c <;> cases Bits.val ρ cs <;> cases Bits.val ρ b <;> rfl
theorem one_val (ρ : BEnv) : Bits.val ρ [0] = true := rfl
theorem and_val (ρ : BEnv) {a b c : Bits} (h : a.and b = some c) : Bits.val ρ c = (Bits.val ρ a && Bits.val ρ b) := by
  unfold Bits.and at h
  split at h
  · cases h; rfl
  · cases h; rw [one_val]; simp
  · cases h; simp [Bits.val]
  · cases h; rw [one_val]; simp
  · cases h' : beqL a b <;> simp only [h', Bool.cond_true, Bool.cond_false] at h <;> cases h; rw [beqL_eq h']; simp
theorem or_val (ρ : BEnv) {a b c : Bits} (h : a.or b = some c) : Bits.val ρ c = (Bits.val ρ a || Bits.val ρ b) := by
  unfold Bits.or at h
  split at h
  · cases h; simp [Bits.val]
  · cases h; rw [one_val]; simp
  · cases h; simp [Bits.val]
  · cases h; rw [one_val]; simp
  · cases h' : beqL a b <;> simp only [h', Bool.cond_true, Bool.cond_false] at h <;> cases h; rw [beqL_eq h']; simp

def opt2 (f : Bits → Bits → Option Bits) : Option Bits → Option Bits → Option Bits
  | some a, some b => f a b
  | _, _ => none
/-- Where bit `j` comes from. -/
def nb : WE → Nat → Option Bits
  | .atom i w, j => bif Nat.blt j w && Nat.blt j 256 then some [256 * i + j + 1] else bif Nat.blt j w then none else some []
  | .lit n w, j => bif Nat.blt j w && n.testBit j then some [0] else some []
  | .and a b, j => match nb a j with
    | some [] => some []
    | x => opt2 Bits.and x (nb b j)
  | .or a b, j => opt2 Bits.or (nb a j) (nb b j)
  | .xor a b, j => opt2 (fun x y => some (x.xor y)) (nb a j) (nb b j)
  | .not w a, j => bif Nat.blt j w then (nb a j).map (Bits.xor [0]) else some []
  | .shl w k a, j => bif Nat.blt j w && Nat.ble k j then nb a (j - k) else some []
  | .shr k a, j => nb a (k + j)
  | .trunc w a, j => bif Nat.blt j w then nb a j else some []
  | .ext s l a, j => bif Nat.blt j l then nb a (s + j) else some []
  | .app m a b, j => bif Nat.blt j m then nb b j else nb a (j - m)
  | .sext w v a, j => bif Nat.blt j v then (bif Nat.blt j w then nb a j else nb a (w - 1)) else some []
  | .asr w k a, j => bif Nat.blt j w then (bif Nat.blt (k + j) w then nb a (k + j) else nb a (w - 1)) else some []
  | .ror w k a, j => bif Nat.blt j w then nb a ((k + j) % w) else some []
  | .rbit w a, j => bif Nat.blt j w then nb a (w - 1 - j) else some []

private theorem blt_dec (a b : Nat) : Nat.blt a b = decide (a < b) := by
  by_cases h : a < b
  · simp [h]
  · have : Nat.blt a b = false := by cases h' : Nat.blt a b; · rfl
                                     · exact absurd (by simpa using h') h
    simp [h, this]
theorem nb_ok (ρ : BEnv) : ∀ (e : WE) (j : Nat) (b : Bits), nb e j = some b → e.bit ρ j = Bits.val ρ b := by
  have zero : Bits.val ρ [] = false := rfl
  intro e
  induction e with
  | atom i w =>
    intro j b h; simp only [nb, blt_dec] at h; simp only [WE.bit]
    by_cases h1 : j < w
    · by_cases h2 : j < 256
      · simp only [h1, h2, decide_true, Bool.true_and, Bool.cond_true, Option.some.injEq] at h ⊢
        subst h
        simp only [Bits.val, bv1, Bool.xor_false, show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
      · simp [h1, h2] at h
    · simp [h1] at h ⊢; subst h; rfl
  | lit n w =>
    intro j b h; simp only [nb, blt_dec] at h; simp only [WE.bit]
    cases h1 : (decide (j < w) && n.testBit j) <;> simp only [h1, Bool.cond_true, Bool.cond_false, Option.some.injEq] at h <;> subst h <;> rfl
  | and x y ihx ihy =>
    intro j b h; simp only [nb] at h; simp only [WE.bit]
    split at h
    · rename_i h1; cases h; rw [ihx j _ h1, zero]; rfl
    · cases h1 : nb x j with
      | none => rw [h1] at h; cases h
      | some a =>
        cases h2 : nb y j with
        | none => rw [h1, h2] at h; cases h
        | some c => rw [h1, h2] at h; rw [ihx j _ h1, ihy j _ h2]; exact (and_val ρ h).symm
  | or x y ihx ihy =>
    intro j b h; simp only [nb] at h; simp only [WE.bit]
    cases h1 : nb x j with
    | none => rw [h1] at h; cases h
    | some a =>
      cases h2 : nb y j with
      | none => rw [h1, h2] at h; cases h
      | some c => rw [h1, h2] at h; rw [ihx j _ h1, ihy j _ h2]; exact (or_val ρ h).symm
  | xor x y ihx ihy =>
    intro j b h; simp only [nb] at h; simp only [WE.bit]
    cases h1 : nb x j with
    | none => rw [h1] at h; cases h
    | some a =>
      cases h2 : nb y j with
      | none => rw [h1, h2] at h; cases h
      | some c => rw [h1, h2] at h; cases h; rw [ihx j _ h1, ihy j _ h2, xor_val]
  | not w a ih =>
    intro j b h; simp only [nb, blt_dec] at h; simp only [WE.bit]
    by_cases h1 : j < w
    · simp only [h1, decide_true, Bool.cond_true, Option.map_eq_some_iff] at h
      obtain ⟨c, h2, rfl⟩ := h
      rw [ih j _ h2, xor_val, one_val]; simp [h1]
    · simp [h1] at h ⊢; subst h; rfl
  | shl w k a ih =>
    intro j b h
    have e : Nat.ble k j = decide (k ≤ j) := by
      by_cases h : k ≤ j
      · simp [h, Nat.ble_eq_true_of_le h]
      · have : Nat.ble k j = false := by cases h' : Nat.ble k j; · rfl
                                         · exact absurd (Nat.le_of_ble_eq_true h') h
        simp [h, this]
    simp only [nb, blt_dec, e] at h; simp only [WE.bit]
    by_cases h1 : j < w <;> by_cases h2 : k ≤ j <;> simp [h1, h2] at h ⊢ <;> first | exact ih _ _ h | (subst h; rfl)
  | shr k a ih => intro j b h; exact ih _ _ h
  | trunc w a ih =>
    intro j b h; simp only [nb, blt_dec] at h; simp only [WE.bit]
    by_cases h1 : j < w <;> simp [h1] at h ⊢ <;> first | exact ih _ _ h | (subst h; rfl)
  | ext s l a ih =>
    intro j b h; simp only [nb, blt_dec] at h; simp only [WE.bit]
    by_cases h1 : j < l <;> simp [h1] at h ⊢ <;> first | exact ih _ _ h | (subst h; rfl)
  | app m x y ihx ihy =>
    intro j b h; simp only [nb, blt_dec] at h; simp only [WE.bit]
    by_cases h1 : j < m <;> simp [h1] at h ⊢ <;> first | exact ihy _ _ h | exact ihx _ _ h
  | sext w v a ih =>
    intro j b h; simp only [nb, blt_dec] at h; simp only [WE.bit]
    by_cases h1 : j < v <;> by_cases h2 : j < w <;> simp [h1, h2] at h ⊢ <;> first | exact ih _ _ h | (subst h; rfl)
  | asr w k a ih =>
    intro j b h; simp only [nb, blt_dec] at h; simp only [WE.bit]
    by_cases h1 : j < w <;> by_cases h2 : k + j < w <;> simp [h1, h2] at h ⊢ <;> first | exact ih _ _ h | (subst h; rfl)
  | ror w k a ih =>
    intro j b h; simp only [nb, blt_dec] at h; simp only [WE.bit]
    by_cases h1 : j < w <;> simp [h1] at h ⊢ <;> first | exact ih _ _ h | (subst h; rfl)
  | rbit w a ih =>
    intro j b h; simp only [nb, blt_dec] at h; simp only [WE.bit]
    by_cases h1 : j < w <;> simp [h1] at h ⊢ <;> first | exact ih _ _ h | (subst h; rfl)

/-- The bits below `n` are the same. -/
def sameB (a b : WE) : Nat → Bool
  | 0 => true
  | n + 1 => (match nb a n, nb b n with
    | some x, some y => beqL x y
    | _, _ => false) && sameB a b n
theorem sameB_ok (ρ : BEnv) (a b : WE) : ∀ n, sameB a b n = true → ∀ j < n, a.bit ρ j = b.bit ρ j
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, j, hj => by
    simp only [sameB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | rfl
    · exact sameB_ok ρ a b n h.2 j h1
    · have h := h.1
      split at h
      · rename_i x y h1 h2; rw [nb_ok ρ a _ _ h1, nb_ok ρ b _ _ h2, beqL_eq h]
      · cases h

/-! ### What the operations do to the bits -/

/-- `e` describes the word. -/
def Wd (ρ : BEnv) {w : Nat} (x : BitVec w) (e : WE) : Prop := ∀ j, x.getLsbD j = e.bit ρ j

section
variable {ρ : BEnv} {w v : Nat} {x y : BitVec w} {z : BitVec v} {a b : WE}
theorem Wd.atom (i : Nat) (h : ρ.getD i (fun _ => false) = x.getLsbD) : Wd ρ x (.atom i w) := fun j => by
  simp only [WE.bit, BEnv.bit, h]
  by_cases h1 : j < w
  · simp [h1]
  · simp [h1, BitVec.getLsbD_of_ge x j (by omega)]
theorem Wd.lit (n : Nat) : Wd ρ (BitVec.ofNat w n) (.lit n w) := fun j => by rw [BitVec.getLsbD_ofNat]; rfl
theorem Wd.and (h : Wd ρ x a) (h' : Wd ρ y b) : Wd ρ (x &&& y) (.and a b) := fun j => by rw [BitVec.getLsbD_and, h, h']; rfl
theorem Wd.or (h : Wd ρ x a) (h' : Wd ρ y b) : Wd ρ (x ||| y) (.or a b) := fun j => by rw [BitVec.getLsbD_or, h, h']; rfl
theorem Wd.xor (h : Wd ρ x a) (h' : Wd ρ y b) : Wd ρ (x ^^^ y) (.xor a b) := fun j => by rw [BitVec.getLsbD_xor, h, h']; rfl
theorem Wd.not (h : Wd ρ x a) : Wd ρ (~~~x) (.not w a) := fun j => by rw [BitVec.getLsbD_not, h]; rfl
theorem Wd.shl (k : Nat) (h : Wd ρ x a) : Wd ρ (x <<< k) (.shl w k a) := fun j => by
  rw [BitVec.getLsbD_shiftLeft, h]; simp only [WE.bit]
  by_cases h1 : j < k
  · simp [h1, show ¬ k ≤ j by omega]
  · simp [h1, show k ≤ j by omega]
theorem Wd.shr (k : Nat) (h : Wd ρ x a) : Wd ρ (x >>> k) (.shr k a) := fun j => by rw [BitVec.getLsbD_ushiftRight, h]; rfl
theorem Wd.trunc (n : Nat) (h : Wd ρ x a) : Wd ρ (x.setWidth n) (.trunc n a) := fun j => by rw [BitVec.getLsbD_setWidth, h]; rfl
theorem Wd.ext (s l : Nat) (h : Wd ρ x a) : Wd ρ (x.extractLsb' s l) (.ext s l a) := fun j => by rw [BitVec.getLsbD_extractLsb', h]; rfl
theorem Wd.app (h : Wd ρ x a) (h' : Wd ρ z b) : Wd ρ (x ++ z) (.app v a b) := fun j => by rw [BitVec.getLsbD_append, h, h']; rfl
theorem Wd.sext (n : Nat) (h : Wd ρ x a) : Wd ρ (x.signExtend n) (.sext w n a) := fun j => by
  rw [BitVec.getLsbD_signExtend, h, BitVec.msb_eq_getLsbD_last, h]; rfl
theorem Wd.asr (k : Nat) (h : Wd ρ x a) : Wd ρ (x.sshiftRight k) (.asr w k a) := fun j => by
  rw [BitVec.getLsbD_sshiftRight, h, BitVec.msb_eq_getLsbD_last, h]; simp only [WE.bit]
  by_cases h1 : j < w
  · simp [h1, show ¬ w ≤ j by omega]
  · simp [h1, show w ≤ j by omega]
theorem Wd.ror (k : Nat) (hk : Nat.blt k w = true) (h : Wd ρ x a) : Wd ρ (x.rotateRight k) (.ror w k a) := fun j => by
  have hk : k < w := by simpa using hk
  rw [BitVec.getLsbD_rotateRight]; simp only [WE.bit, Nat.mod_eq_of_lt hk]
  by_cases h1 : j < w - k
  · rw [ite_eq_left h1, h, Nat.mod_eq_of_lt (by omega)]; simp [show j < w by omega]
  · rw [ite_eq_right h1, h]
    by_cases h2 : j < w
    · rw [show (k + j) % w = j - (w - k) by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega]
    · simp [h2]
theorem Wd.rbit (h : Wd ρ x a) : Wd ρ x.reverse (.rbit w a) := fun j => by
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD, h]; rfl
theorem Wd.eq (h : Wd ρ x a) (h' : Wd ρ y b) (hs : sameB a b w = true) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [h, h', sameB_ok ρ a b w hs j hj]
end

/-! ### Reading words -/
open Lean Meta CortexM.Machine

deriving instance ToExpr for WE

def bvTy (w : Nat) : Expr := mkApp (mkConst ``BitVec) (mkNatLit w)
def litW (w n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
def bvSet (n w : Nat) (a : Expr) : Expr := mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit w) (mkNatLit n) a
def bvAppend (n k : Nat) (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) (bvTy n) (bvTy k) (bvTy (n + k)) (mkApp2 (mkConst ``BitVec.instHAppendHAddNat) (mkNatLit n) (mkNatLit k)) a b

/-- Width of the type `BitVec w`, `Word`, `Byte`. -/
partial def tyWidth? (ty : Expr) : Option Nat :=
  if ty.isAppOfArity ``BitVec 1 then num ty.appArg!
  else if ty.isConstOf ``Word then some 32 else if ty.isConstOf ``Byte then some 8 else none
where
  /-- A literal, or a sum of literals as the type of `x ++ y` has it. -/
  num (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit? <|> match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do return (← num a) + (← num b)
    | _ => none
def widthOf? (e : Expr) : MetaM (Option Nat) := do
  let ty ← inferType e
  match tyWidth? ty with
  | some w => return some w
  | none => return tyWidth? (← whnfR ty)

/-- Input words so far. -/
abbrev WM := StateRefT (Array Expr) MetaM
/-- A description, and its proof once the list of all inputs is known. -/
abbrev Read := WE × (Expr → MetaM Expr)

/-- Read a word. With `all`, exclusive or, complement and copies of a sign bit are looked into, too. A word that `stop` names is an
input, whatever it is made of. -/
partial def readW (all : Bool) (stop : Expr → Bool) (e : Expr) : WM Read := do
  let some w ← widthOf? e | throwError "width"
  let one (a : Expr) (n : Name) (f : WE → WE) (args : Array (Option Expr)) : WM Read := do
    let (x, h) ← readW all stop a
    return (f x, fun ρ => do mkAppOptM n (#[none, none, none, none] ++ args ++ #[some (← h ρ)]))
  let two (n : Name) (f : WE → WE → WE) (a b : Expr) : WM Read := do
    let (x, h) ← readW all stop a; let (y, h') ← readW all stop b
    return (f x y, fun ρ => do mkAppM n #[← h ρ, ← h' ρ])
  let atom : WM Read := do
    if w > 256 then throwError "width"
    let s ← get
    let i ← match s.findIdx? (· == e) with
      | some i => pure i
      | none => set (s.push e); pure s.size
    return (.atom i w, fun ρ => do
      let f ← mkAppM ``BitVec.getLsbD #[e]
      let d ← withLocalDeclD `j (mkConst ``Nat) fun j => mkLambdaFVars #[j] (mkConst ``false)
      let hy ← mkExpectedTypeHint (← mkEqRefl f) (← mkEq (← mkAppM ``List.getD #[ρ, mkNatLit i, d]) f)
      mkAppOptM ``Wd.atom #[some ρ, some (mkNatLit w), some e, some (mkNatLit i), some hy])
  if stop e then return ← atom
  if let some n := wordLit? e then
    return (.lit n w, fun ρ => do
      mkExpectedTypeHint (← mkAppOptM ``Wd.lit #[some ρ, some (mkNatLit w), some (mkNatLit n)]) (mkApp4 (mkConst ``Wd) ρ (mkNatLit w) e (toExpr (WE.lit n w))))
  let num (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit?
  match e.getAppFnArgs with
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) => if all || (wordLit? b).isSome then two ``Wd.and .and a b else atom
  | (``HOr.hOr, #[_, _, _, _, a, b]) => two ``Wd.or .or a b
  | (``HXor.hXor, #[_, _, _, _, a, b]) => if all then two ``Wd.xor .xor a b else atom
  | (``Complement.complement, #[_, _, a]) => if all then one a ``Wd.not (.not w) #[] else atom
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, k]) => match num k with
    | some k' => one a ``Wd.shl (.shl w k') #[k]
    | none => atom
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, k]) => match num k with
    | some k' => one a ``Wd.shr (.shr k') #[k]
    | none => atom
  | (``BitVec.setWidth, #[_, n, a]) => one a ``Wd.trunc (.trunc w) #[n]
  | (``BitVec.extractLsb', #[_, s, l, a]) => match num s with
    | some s' => one a ``Wd.ext (.ext s' w) #[s, l]
    | none => atom
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) =>
    let some m ← widthOf? b | throwError "width"
    two ``Wd.app (.app m) a b
  | (``BitVec.signExtend, #[v, n, a]) => match num v with
    | some v => if all && v > 0 then one a ``Wd.sext (.sext v w) #[n] else atom
    | none => atom
  | (``BitVec.sshiftRight, #[_, a, k]) => match num k with
    | some k' => if all then one a ``Wd.asr (.asr w k') #[k] else atom
    | none => atom
  | (``BitVec.rotateRight, #[_, a, k]) => match num k with
    | some k' =>
      if k' ≥ w then return ← atom
      let (x, h) ← readW all stop a
      return (.ror w k' x, fun ρ => do mkAppM ``Wd.ror #[k, ← mkExpectedTypeHint (← mkEqRefl (mkConst ``true)) (← mkEq (mkApp2 (mkConst ``Nat.blt) k (mkNatLit w)) (mkConst ``true)), ← h ρ])
    | none => atom
  | (``BitVec.reverse, #[_, a]) => one a ``Wd.rbit (.rbit w) #[]
  | _ => atom

/-- The proof of `a = b` from their bits. -/
def wireProof (w : Nat) (ra rb : Read) (atoms : Array Expr) : MetaM Expr := do
  let ty ← mkArrow (mkConst ``Nat) (mkConst ``Bool)
  let ρ ← mkListLit ty (← atoms.mapM fun x => mkAppM ``BitVec.getLsbD #[x]).toList
  let hs ← mkExpectedTypeHint (← mkEqRefl (mkConst ``true)) (← mkEq (mkApp3 (mkConst ``sameB) (toExpr ra.1) (toExpr rb.1) (mkNatLit w)) (mkConst ``true))
  mkAppM ``Wd.eq #[← ra.2 ρ, ← rb.2 ρ, hs]

/-- Whether the operation at the root only moves the bits of its operands. -/
def moves (e : Expr) : Bool :=
  let lit (x : Expr) := (x.nat? <|> x.rawNatLit?).isSome
  match e.getAppFnArgs with
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, _, k]) | (``HShiftRight.hShiftRight, #[_, _, _, _, _, k]) => lit k
  | (``BitVec.sshiftRight, #[_, _, k]) | (``BitVec.rotateRight, #[_, _, k]) => lit k
  | (``HAnd.hAnd, #[_, _, _, _, x, y]) => (wordLit? x).isSome || (wordLit? y).isSome
  | (``BitVec.setWidth, _) | (``BitVec.extractLsb', _) | (``BitVec.signExtend, _) | (``BitVec.reverse, _)
  | (``Complement.complement, _) | (``HAppend.hAppend, _) => true
  | _ => false

/-- The one word under an operation that moves bits, if it has one. -/
def moved? (e : Expr) : Option Expr :=
  match e.getAppFnArgs with
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, _]) | (``HShiftRight.hShiftRight, #[_, _, _, _, a, _]) => some a
  | (``BitVec.sshiftRight, #[_, a, _]) | (``BitVec.rotateRight, #[_, a, _]) => some a
  | (``HAnd.hAnd, #[_, _, _, _, x, y]) => if (wordLit? y).isSome then some x else some y
  | (``BitVec.setWidth, #[_, _, a]) | (``BitVec.extractLsb', #[_, _, _, a]) | (``BitVec.signExtend, #[_, _, a]) | (``BitVec.reverse, #[_, a]) => some a
  | _ => none

/-- The applications inside a term, literals left out. -/
partial def subterms (e : Expr) (s : Std.HashSet Expr) : Std.HashSet Expr :=
  if !e.isApp || s.contains e || (wordLit? e).isSome || e.nat?.isSome then s
  else e.getAppArgs.foldl (fun s a => subterms a s) (s.insert e)

/-- Proof of an equation of words with the same bits. If the bits of the two sides can't be followed down to the variables, the
largest parts that both sides have in common are taken as inputs: sums, products or overlapping ors, of which both sides only move
the bits. -/
def wireEq? (a b : Expr) : MetaM (Option Expr) := do
  let some w ← widthOf? a | return none
  let attempt (stop : Expr → Bool) : MetaM (Option Expr) := do
    try
      let ((ra, rb), atoms) ← (do let x ← readW true stop a; let y ← readW true stop b; return (x, y) : WM (Read × Read)).run #[]
      unless sameB ra.1 rb.1 w do return none
      return some (← wireProof w ra rb atoms)
    catch _ => return none
  if let some h ← attempt fun _ => false then return some h
  if a == b then return none
  let sa := subterms a {}
  let common := (subterms b {}).fold (init := ({} : Std.HashSet Expr)) fun s e => if sa.contains e then s.insert e else s
  if common.isEmpty then return none
  -- not a part that itself only moves bits: one side may be such a part of the other
  attempt fun e => common.contains e && !moves e

/-- Fields from the lowest bit on: input, first bit, length. Zeros are `none`. -/
def fieldsOf (bs : Array Bits) : Option (Array (Option (Nat × Nat) × Nat)) := do
  let mut out : Array (Option (Nat × Nat) × Nat) := #[]
  let mut seen : Std.HashSet Nat := {}
  for b in bs do
    match b with
    | [] => match out.back? with
      | some (none, l) => out := out.pop.push (none, l + 1)
      | _ => out := out.push (none, 1)
    | [c] =>
      guard (c != 0 && !seen.contains c)
      seen := seen.insert c
      let i := (c - 1) / 256; let j := (c - 1) % 256
      match out.back? with
      | some (some (i', s), l) => if i' == i && s + l == j then out := out.pop.push (some (i, s), l + 1) else out := out.push (some (i, j), 1)
      | _ => out := out.push (some (i, j), 1)
    | _ => none
  return out

/-- For a word `e` that shows one field of an or `X` and is 0 elsewhere (`X` under shifts, masks and extensions), and a literal `c`:
the claim `X.extractLsb' s l = v` for the `v` that gives `c` (0, or 1 for a field of one bit), and from a proof of it the proof of
`e = c`. An or of overlapping parts is 0 where each part is, so the claim can be split by its parts. -/
def wireField? (e : Expr) (c : Nat) : MetaM (Option (Expr × (Expr → MetaM Expr))) := do
  let some w ← widthOf? e | return none
  let mut X := e
  let mut fuel := 16
  while moves X && fuel > 0 do
    let some a := moved? X | return none
    X := a; fuel := fuel - 1
  unless X.isAppOfArity ``HOr.hOr 6 && X != e do return none
  let some wX ← widthOf? X | return none
  try
    let (ra, atoms) ← (readW true (· == X) e).run #[]
    unless atoms.size == 1 do return none
    let mut bs := #[]
    for j in [0:w] do
      let some b := nb ra.1 j | return none
      bs := bs.push b
    let some fs := fieldsOf bs | return none
    let mut fs := fs
    let mut z := 0
    if let some (none, l) := fs[0]? then z := l; fs := fs.extract 1 fs.size
    if let some (none, _) := fs.back? then fs := fs.pop
    let #[(some (0, s), l)] := fs | return none
    let field (y : Expr) : MetaM Expr := do
      let t := if l == w then y else bvSet w l y
      if z == 0 then pure t else mkAppM ``HShiftLeft.hShiftLeft #[t, mkNatLit z]
    let Y := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit wX) (mkNatLit s) (mkNatLit l) X
    let v := if c == 0 then 0 else 1
    unless c == 0 || l == 1 do return none
    let claim ← mkEq Y (litW l v)
    let some h1 ← wireEq? e (← field Y) | return none
    let some h2 ← wireEq? (← field (litW l v)) (litW w c) | return none
    let F ← withLocalDeclD `y (bvTy l) fun y => do mkLambdaFVars #[y] (← field y)
    return some (claim, fun h => do mkEqTrans h1 (← mkEqTrans (← mkCongrArg F h) h2))
  catch _ => return none

/-- Normal form of a word that is put together from fields. -/
def wireNorm (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some w ← widthOf? e | return none
  try
    let (ra, atoms) ← (readW false (fun _ => false) e).run #[]
    let mut bs := #[]
    for j in [0:w] do
      let some b := nb ra.1 j | return none
      bs := bs.push b
    let some fs := fieldsOf bs | return none
    let mut fs := fs
    let mut z := 0
    if let some (none, l) := fs[0]? then z := l; fs := fs.extract 1 fs.size
    if let some (none, _) := fs.back? then fs := fs.pop
    let shl (x : Expr) (k : Nat) : MetaM Expr := if k == 0 then pure x else mkAppM ``HShiftLeft.hShiftLeft #[x, mkNatLit k]
    let new ← if fs.isEmpty then pure (litW w 0) else do
      let ws ← atoms.mapM fun x => return (← widthOf? x).getD 0
      let one (f : Option (Nat × Nat) × Nat) : Expr := match f with
        | (none, l) => litW l 0
        | (some (i, s), l) => if s == 0 then (if l == ws[i]! then atoms[i]! else bvSet l ws[i]! atoms[i]!)
          else mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit ws[i]!) (mkNatLit s) (mkNatLit l) atoms[i]!
      match fs with
      | #[(some (i, s), l)] =>
        if s > 0 && s + l == ws[i]! && z == 0 && ws[i]! ≤ w then
          let x ← mkAppM ``HShiftRight.hShiftRight #[atoms[i]!, mkNatLit s]
          pure (if ws[i]! == w then x else bvSet w ws[i]! x)
        else if s == 0 && ws[i]! == w && z + l == w then shl atoms[i]! z
        else shl (if l == w then one fs[0]! else bvSet w l (one fs[0]!)) z
      | _ =>
        -- a rotated word stays one: its two halves would say less to arithmetic
        let ror : Option Expr := match fs with
          | #[(some (i, s), l), (some (i', 0), l')] =>
            if i == i' && w ≥ 32 && z == 0 && ws[i]! == w && s == l' && l + l' == w then
              some (mkApp3 (mkConst ``BitVec.rotateRight) (mkNatLit w) atoms[i]! (mkNatLit s)) else none
          | _ => none
        if let some r := ror then pure r else
        let mut cur := one fs.back!; let mut l := fs.back!.2
        for f in fs.pop.reverse do
          cur := bvAppend l f.2 cur (one f); l := l + f.2
        shl (if l == w then cur else bvSet w l cur) z
    if new == e then return none
    let (rb, atoms') ← (readW false (fun _ => false) new).run atoms
    if atoms'.size != atoms.size then return none
    return some (new, mkExpectedPropHint (← wireProof w ra rb atoms) (← mkEq e new))
  catch _ => return none

/-- Whether the normal form can say more than the rewrites for single operations. -/
def wireRoot (e : Expr) : Bool :=
  let lit (x : Expr) := (wordLit? x).isSome
  let inner (a : Expr) : Bool := match a.getAppFnArgs with
    | (``HOr.hOr, _) | (``HAppend.hAppend, _) | (``BitVec.extractLsb', _) => true
    | (``HShiftLeft.hShiftLeft, #[_, _, _, _, _, k]) | (``HShiftRight.hShiftRight, #[_, _, _, _, _, k]) | (``BitVec.rotateRight, #[_, _, k]) => k.nat?.isSome
    | (``HAnd.hAnd, #[_, _, _, _, _, b]) => lit b
    | (``BitVec.setWidth, _) => true
    | _ => false
  match e.getAppFnArgs with
  | (``HOr.hOr, #[_, _, _, _, a, b]) => inner a || inner b
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) => lit b && inner a
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => inner a || inner b
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, k]) | (``HShiftRight.hShiftRight, #[_, _, _, _, a, k]) => k.nat?.isSome && inner a
  | (``BitVec.rotateRight, #[_, a, k]) => k.nat?.isSome && inner a
  | (``BitVec.extractLsb', #[_, s, _, a]) => s.nat?.isSome && inner a
  | (``BitVec.setWidth, #[_, _, a]) => inner a
  | _ => false

def wireStep (e : Expr) : Simp.SimpM Simp.Step := do
  unless wireRoot e do return .continue
  let some (new, h) ← wireNorm e | return .continue
  return .visit { expr := new, proof? := some h }
simproc_decl wireOr ((_ ||| _ : BitVec _)) := wireStep
simproc_decl wireAnd ((_ &&& _ : BitVec _)) := wireStep
simproc_decl wireApp ((_ ++ _ : BitVec _)) := wireStep
simproc_decl wireShl (_ <<< _) := wireStep
simproc_decl wireShr (_ >>> _) := wireStep
simproc_decl wireRor (BitVec.rotateRight _ _) := wireStep
simproc_decl wireExt (BitVec.extractLsb' _ _ _) := wireStep
simproc_decl wireSet (BitVec.setWidth _ _) := wireStep

/-- A masked word of which the mask keeps only zeros, such as the low bits of `x <<< 3`, is the number 0. -/
simproc_decl maskZero ((_ &&& _ : BitVec _)) := fun e => do
  let (``HAnd.hAnd, #[_, _, _, _, a, b]) := e.getAppFnArgs | return .continue
  unless (wordLit? b).isSome && moves a do return .continue
  let some (new, h) ← wireNorm e | return .continue
  unless (wordLit? new).isSome do return .continue
  return .done { expr := new, proof? := some h }

example (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.setWidth 32 (BitVec.setWidth 8 x) <<< 3)) &&& 7#32 = 0#32 := by
  simp only [maskZero]

/-- A mask stands on the right, where the other rules look for it. -/
simproc_decl maskFlip ((_ &&& _ : BitVec _)) := fun e => do
  let (``HAnd.hAnd, #[_, _, _, _, a, b]) := e.getAppFnArgs | return .continue
  unless (wordLit? a).isSome && (wordLit? b).isNone do return .continue
  return .visit { expr := ← mkAppM ``HAnd.hAnd #[b, a], proof? := some (← mkAppM ``BitVec.and_comm #[a, b]) }

example (x : BitVec 32) : 7#32 &&& BitVec.setWidth 32 (BitVec.setWidth 5 x) <<< 3 = 0#32 := by simp only [maskFlip, wireAnd]

example (x y : BitVec 32) : ((x &&& 0xffff00ff#32) ||| ((y.setWidth 8).setWidth 32 <<< 8)).extractLsb' 8 16 = (x.extractLsb' 16 8 ++ y.setWidth 8 : BitVec 16) := by
  simp only [wireOr, wireAnd, wireExt, wireSet, wireShl, wireApp]
example (x : BitVec 64) : ((x <<< 8) >>> 16) &&& 0xf0#64 = (x.extractLsb' 12 4).setWidth 64 <<< 4 := by
  simp only [wireOr, wireAnd, wireExt, wireSet, wireShl, wireShr, wireApp]
-- a 64-bit value in two words: bytes of both halves put together again
example (hi lo : BitVec 32) : ((hi ++ lo) >>> 24).setWidth 16 = (hi.setWidth 8 ++ lo.extractLsb' 24 8 : BitVec 16) := by
  simp only [wireOr, wireAnd, wireExt, wireSet, wireShl, wireShr, wireApp]
-- a byte-order swap of a word, written with shifts and masks, is four fields
example (x : BitVec 32) : (x <<< 24) ||| ((x &&& 0xff00#32) <<< 8) ||| ((x >>> 8) &&& 0xff00#32) ||| (x >>> 24) =
    (x.setWidth 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8 : BitVec 32) := by
  simp only [wireOr, wireAnd, wireExt, wireSet, wireShl, wireShr, wireApp]
-- the same sum on both sides is an input, and only its bits are moved
example (x y : BitVec 32) : ((x + y ||| x * 3#32) >>> 8) &&& 1#32 = BitVec.signExtend 32 (BitVec.setWidth 16 ((x + y ||| x * 3#32) >>> 8)) &&& 1#32 := by
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, a, b) := (← g.getType).eq? | throwError "eq"
    let some h ← wireEq? a b | throwError "not equal bit by bit"
    g.assign h
-- one side is a part of the other
example (x y : BitVec 32) : (x + y ||| x * 3#32) <<< 23 >>> 31 = BitVec.signExtend 32 (BitVec.setWidth 16 ((x + y ||| x * 3#32) <<< 23 >>> 31)) := by
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, a, b) := (← g.getType).eq? | throwError "eq"
    let some h ← wireEq? a b | throwError "not equal bit by bit"
    g.assign h
-- a masked or is 0 when one field of the or is
example (x y : BitVec 32) (h : (x + y ||| x * 3#32).extractLsb' 8 1 = 0#1) :
    BitVec.setWidth 64 (BitVec.setWidth 16 ((x + y ||| x * 3#32) >>> 8)) &&& 1#64 = 0#64 := by
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    g.withContext do
      let some (_, a, _) := (← g.getType).eq? | throwError "eq"
      let some (claim, pf) ← wireField? a 0 | throwError "no field"
      let some d := (← Lean.getLCtx).findFromUserName? `h | throwError "h"
      unless ← Lean.Meta.isDefEq claim d.type do throwError "claim {claim}"
      g.assign (← pf d.toExpr)
example (x y : BitVec 32) (h : (x + y ||| x * 3#32).extractLsb' 8 1 = 0#1) :
    BitVec.setWidth 16 ((x + y ||| x * 3#32) <<< 23 >>> 31) = 0#16 := by
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    g.withContext do
      let some (_, a, _) := (← g.getType).eq? | throwError "eq"
      let some (claim, pf) ← wireField? a 0 | throwError "no field"
      let some d := (← Lean.getLCtx).findFromUserName? `h | throwError "h"
      unless ← Lean.Meta.isDefEq claim d.type do throwError "claim {claim}"
      g.assign (← pf d.toExpr)
example (x y : BitVec 32) (h : (x + y ||| x * 3#32).extractLsb' 8 1 = 1#1) :
    BitVec.setWidth 64 (BitVec.setWidth 16 ((x + y ||| x * 3#32) >>> 8)) &&& 1#64 = 1#64 := by
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    g.withContext do
      let some (_, a, _) := (← g.getType).eq? | throwError "eq"
      let some (claim, pf) ← wireField? a 1 | throwError "no field"
      let some d := (← Lean.getLCtx).findFromUserName? `h | throwError "h"
      unless ← Lean.Meta.isDefEq claim d.type do throwError "claim {claim}"
      g.assign (← pf d.toExpr)
end CortexM.Prove
