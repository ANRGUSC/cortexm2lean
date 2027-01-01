import CortexM.Prove.Attr
import CortexM.Prove.Linear
import CortexM.Prove.Rules
import Std.Data.HashMap
/-! Rewrites for values of registers and conditions, and the simproc for sums. -/
namespace CortexM.Prove

/-- Experiment: whether a rule is on. -/
def ruleOn (n : String) : BaseIO Bool := return !(((← IO.getEnv "CMOFF").getD "").splitOn ",").contains n
/-- Debug output, to the file that `CMLOG` names. -/
def cmLog (s : Unit → Lean.MetaM String) : Lean.MetaM Unit := do
  if let some f := ← IO.getEnv "CMLOG" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn (← s ()); h.flush
open CortexM.Machine

theorem WP.cast {E G r pc f it C Q r' f' C'} (hr : r = r') (hf : f = f') (hC : C = C')
    (h : WP E G r' pc f' it C' Q) : WP E G r pc f it C Q := by subst hr hf hC; exact h

theorem eqHint {α : Type} {a b : α} (h : a = b) : a = b := h

theorem upd_congr {r r' : Reg → Word} {v v' : Word} (k : Reg) (hr : r = r') (hv : v = v') : upd r k v = upd r' k v' := by
  subst hr hv; rfl
theorem subFlags_congr {a a' b b' : Word} (ha : a = a') (hb : b = b') : subFlags a b (a - b) = subFlags a' b' (a' - b') := by
  subst ha hb; rfl

theorem seg_zero (b : Word) (n : Nat) : b = Seg.at (b, n) 0 := by simp [Seg.at]
theorem seg_sym (b x : Word) (n : Nat) : b + x = Seg.at (b, n) x.toNat := by simp [Seg.at]

theorem holds_ite {c : Cond} {p : Prop} [Decidable p] {f g : Flags} :
    c.holds (if p then f else g) = if p then c.holds f else c.holds g := by split <;> rfl

theorem holds_ite_prop {c : Cond} {p : Prop} [Decidable p] {f g : Flags} {P1 P2 : Prop} (h1 : (c.holds f = true) = P1)
    (h2 : (c.holds g = true) = P2) : (c.holds (if p then f else g) = true) = ((p ∧ P1) ∨ (¬ p ∧ P2)) := by
  subst h1 h2; by_cases h : p <;> simp [h]

/-- CMN with a constant is CMP with its negation. -/
theorem addFlags_neg (a b : Word) (h0 : b ≠ 0) (h1 : b ≠ 0x80000000#32) :
    addFlags a b false (a + b) = subFlags a (-b) (a - -b) := by
  have e : a - -b = a + b := by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]
  rw [e]
  have hb : 0 < b.toNat := by
    rcases Nat.eq_zero_or_pos b.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
    · exact h
  have hn : (-b).toNat = 2 ^ 32 - b.toNat := by rw [BitVec.toNat_neg]; have := b.isLt; omega
  have hm : (-b).msb = !b.msb := by
    have h2 : b.toNat ≠ 2 ^ 31 := fun h => h1 (BitVec.eq_of_toNat_eq (by simpa using h))
    rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, hn]; have := b.isLt
    by_cases h : 2 ^ (32 - 1) ≤ b.toNat <;> simp [h] <;> omega
  simp only [addFlags, subFlags, hm, BitVec.le_def, hn]
  congr 1
  · simp
  · cases a.msb <;> cases b.msb <;> rfl

theorem logicFlags_logic (f : Flags) (c c' : Bool) (r r' : Word) :
    logicFlags (logicFlags f c r) c' r' = logicFlags f c' r' := rfl

@[cm_val] theorem setWidth_eq_ofNat {w n : Nat} (x : BitVec w) (k : Nat) (h : w ≤ n) (hk : k < 2 ^ w) :
    (x.setWidth n = BitVec.ofNat n k) = (x = BitVec.ofNat w k) := by
  apply propext
  have : 2 ^ w ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) h
  have := x.isLt
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk]
@[cm_val] theorem setWidth_ne_ofNat {w n : Nat} (x : BitVec w) (k : Nat) (h : w ≤ n) (hk : 2 ^ w ≤ k ∧ k < 2 ^ n) :
    (x.setWidth n = BitVec.ofNat n k) = False := by
  apply propext; simp only [iff_false]; intro e
  have := x.isLt
  have := Nat.pow_le_pow_right (n := 2) (by omega) h
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega

@[cm_val] theorem rot0 (x : Word) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_rotateRight, hi]

/-! Bytes put together. -/
theorem join {m k : Nat} (x : BitVec m) (y : BitVec k) (h : m ≤ 32) :
    x.setWidth 32 ||| y.setWidth 32 <<< m = (y ++ x).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h1 : i < m
  · simp [h1]
  · simp [h1, BitVec.getLsbD_of_ge x i (by omega), show i - m < 32 by omega]
theorem join_add {m k : Nat} (x : BitVec m) (y : BitVec k) :
    x.setWidth 32 + y.setWidth 32 <<< m = x.setWidth 32 ||| y.setWidth 32 <<< m := by
  apply BitVec.add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h1 : i < m
  · simp [h1]
  · simp [BitVec.getLsbD_of_ge x i (by omega)]
@[cm_val] theorem shr_app {m k : Nat} (x : BitVec m) (y : BitVec k) (h : k + m ≤ 32) :
    (BitVec.setWidth 32 (y ++ x)) >>> m = y.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h1 : m + i < 32
  · simp [h1, show ¬ m + i < m by omega]
  · simp only [h1, decide_false, Bool.false_and]; symm; apply BitVec.getLsbD_of_ge; omega
theorem toNat_app {m k : Nat} (x : BitVec m) (y : BitVec k) : (y ++ x).toNat = y.toNat * 2 ^ m + x.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt x.isLt, Nat.shiftLeft_eq]
@[cm_val] theorem join8_8 (x : BitVec 8) (y : BitVec 8) :
    x.setWidth 32 ||| y.setWidth 32 <<< 8 = (y ++ x : BitVec 16).setWidth 32 := join x y (by omega)
@[cm_val] theorem join8_8' (x : BitVec 8) (y : BitVec 8) :
    y.setWidth 32 <<< 8 ||| x.setWidth 32 = (y ++ x : BitVec 16).setWidth 32 := (BitVec.or_comm _ _).trans (join x y (by omega))
@[cm_val] theorem joina8_8 (x : BitVec 8) (y : BitVec 8) :
    x.setWidth 32 + y.setWidth 32 <<< 8 = (y ++ x : BitVec 16).setWidth 32 := (join_add x y).trans (join x y (by omega))
@[cm_val] theorem joina8_8' (x : BitVec 8) (y : BitVec 8) :
    y.setWidth 32 <<< 8 + x.setWidth 32 = (y ++ x : BitVec 16).setWidth 32 := (BitVec.add_comm _ _).trans ((join_add x y).trans (join x y (by omega)))
@[cm_val] theorem joino8_8 (x : BitVec 8) (y : BitVec 8) (z : Word) :
    z ||| x.setWidth 32 ||| y.setWidth 32 <<< 8 = z ||| (y ++ x : BitVec 16).setWidth 32 := (BitVec.or_assoc _ _ _).trans (congrArg (z ||| ·) (join x y (by omega)))
@[cm_val] theorem joinr8_8 (x : BitVec 8) (y : BitVec 8) (z : Word) :
    x.setWidth 32 ||| (y.setWidth 32 <<< 8 ||| z) = (y ++ x : BitVec 16).setWidth 32 ||| z := (BitVec.or_assoc _ _ _).symm.trans (congrArg (· ||| z) (join x y (by omega)))
@[cm_val] theorem join16_8 (x : BitVec 16) (y : BitVec 8) :
    x.setWidth 32 ||| y.setWidth 32 <<< 16 = (y ++ x : BitVec 24).setWidth 32 := join x y (by omega)
@[cm_val] theorem join16_8' (x : BitVec 16) (y : BitVec 8) :
    y.setWidth 32 <<< 16 ||| x.setWidth 32 = (y ++ x : BitVec 24).setWidth 32 := (BitVec.or_comm _ _).trans (join x y (by omega))
@[cm_val] theorem joina16_8 (x : BitVec 16) (y : BitVec 8) :
    x.setWidth 32 + y.setWidth 32 <<< 16 = (y ++ x : BitVec 24).setWidth 32 := (join_add x y).trans (join x y (by omega))
@[cm_val] theorem joina16_8' (x : BitVec 16) (y : BitVec 8) :
    y.setWidth 32 <<< 16 + x.setWidth 32 = (y ++ x : BitVec 24).setWidth 32 := (BitVec.add_comm _ _).trans ((join_add x y).trans (join x y (by omega)))
@[cm_val] theorem joino16_8 (x : BitVec 16) (y : BitVec 8) (z : Word) :
    z ||| x.setWidth 32 ||| y.setWidth 32 <<< 16 = z ||| (y ++ x : BitVec 24).setWidth 32 := (BitVec.or_assoc _ _ _).trans (congrArg (z ||| ·) (join x y (by omega)))
@[cm_val] theorem joinr16_8 (x : BitVec 16) (y : BitVec 8) (z : Word) :
    x.setWidth 32 ||| (y.setWidth 32 <<< 16 ||| z) = (y ++ x : BitVec 24).setWidth 32 ||| z := (BitVec.or_assoc _ _ _).symm.trans (congrArg (· ||| z) (join x y (by omega)))
@[cm_val] theorem join24_8 (x : BitVec 24) (y : BitVec 8) :
    x.setWidth 32 ||| y.setWidth 32 <<< 24 = (y ++ x : BitVec 32).setWidth 32 := join x y (by omega)
@[cm_val] theorem join24_8' (x : BitVec 24) (y : BitVec 8) :
    y.setWidth 32 <<< 24 ||| x.setWidth 32 = (y ++ x : BitVec 32).setWidth 32 := (BitVec.or_comm _ _).trans (join x y (by omega))
@[cm_val] theorem joina24_8 (x : BitVec 24) (y : BitVec 8) :
    x.setWidth 32 + y.setWidth 32 <<< 24 = (y ++ x : BitVec 32).setWidth 32 := (join_add x y).trans (join x y (by omega))
@[cm_val] theorem joina24_8' (x : BitVec 24) (y : BitVec 8) :
    y.setWidth 32 <<< 24 + x.setWidth 32 = (y ++ x : BitVec 32).setWidth 32 := (BitVec.add_comm _ _).trans ((join_add x y).trans (join x y (by omega)))
@[cm_val] theorem joino24_8 (x : BitVec 24) (y : BitVec 8) (z : Word) :
    z ||| x.setWidth 32 ||| y.setWidth 32 <<< 24 = z ||| (y ++ x : BitVec 32).setWidth 32 := (BitVec.or_assoc _ _ _).trans (congrArg (z ||| ·) (join x y (by omega)))
@[cm_val] theorem joinr24_8 (x : BitVec 24) (y : BitVec 8) (z : Word) :
    x.setWidth 32 ||| (y.setWidth 32 <<< 24 ||| z) = (y ++ x : BitVec 32).setWidth 32 ||| z := (BitVec.or_assoc _ _ _).symm.trans (congrArg (· ||| z) (join x y (by omega)))
@[cm_val] theorem join16_16 (x : BitVec 16) (y : BitVec 16) :
    x.setWidth 32 ||| y.setWidth 32 <<< 16 = (y ++ x : BitVec 32).setWidth 32 := join x y (by omega)
@[cm_val] theorem join16_16' (x : BitVec 16) (y : BitVec 16) :
    y.setWidth 32 <<< 16 ||| x.setWidth 32 = (y ++ x : BitVec 32).setWidth 32 := (BitVec.or_comm _ _).trans (join x y (by omega))
@[cm_val] theorem joina16_16 (x : BitVec 16) (y : BitVec 16) :
    x.setWidth 32 + y.setWidth 32 <<< 16 = (y ++ x : BitVec 32).setWidth 32 := (join_add x y).trans (join x y (by omega))
@[cm_val] theorem joina16_16' (x : BitVec 16) (y : BitVec 16) :
    y.setWidth 32 <<< 16 + x.setWidth 32 = (y ++ x : BitVec 32).setWidth 32 := (BitVec.add_comm _ _).trans ((join_add x y).trans (join x y (by omega)))
@[cm_val] theorem joino16_16 (x : BitVec 16) (y : BitVec 16) (z : Word) :
    z ||| x.setWidth 32 ||| y.setWidth 32 <<< 16 = z ||| (y ++ x : BitVec 32).setWidth 32 := (BitVec.or_assoc _ _ _).trans (congrArg (z ||| ·) (join x y (by omega)))
@[cm_val] theorem joinr16_16 (x : BitVec 16) (y : BitVec 16) (z : Word) :
    x.setWidth 32 ||| (y.setWidth 32 <<< 16 ||| z) = (y ++ x : BitVec 32).setWidth 32 ||| z := (BitVec.or_assoc _ _ _).symm.trans (congrArg (· ||| z) (join x y (by omega)))
@[cm_val] theorem join8_24 (x : BitVec 8) (y : BitVec 24) :
    x.setWidth 32 ||| y.setWidth 32 <<< 8 = (y ++ x : BitVec 32).setWidth 32 := join x y (by omega)
@[cm_val] theorem join8_24' (x : BitVec 8) (y : BitVec 24) :
    y.setWidth 32 <<< 8 ||| x.setWidth 32 = (y ++ x : BitVec 32).setWidth 32 := (BitVec.or_comm _ _).trans (join x y (by omega))
@[cm_val] theorem joina8_24 (x : BitVec 8) (y : BitVec 24) :
    x.setWidth 32 + y.setWidth 32 <<< 8 = (y ++ x : BitVec 32).setWidth 32 := (join_add x y).trans (join x y (by omega))
@[cm_val] theorem joina8_24' (x : BitVec 8) (y : BitVec 24) :
    y.setWidth 32 <<< 8 + x.setWidth 32 = (y ++ x : BitVec 32).setWidth 32 := (BitVec.add_comm _ _).trans ((join_add x y).trans (join x y (by omega)))
@[cm_val] theorem joino8_24 (x : BitVec 8) (y : BitVec 24) (z : Word) :
    z ||| x.setWidth 32 ||| y.setWidth 32 <<< 8 = z ||| (y ++ x : BitVec 32).setWidth 32 := (BitVec.or_assoc _ _ _).trans (congrArg (z ||| ·) (join x y (by omega)))
@[cm_val] theorem joinr8_24 (x : BitVec 8) (y : BitVec 24) (z : Word) :
    x.setWidth 32 ||| (y.setWidth 32 <<< 8 ||| z) = (y ++ x : BitVec 32).setWidth 32 ||| z := (BitVec.or_assoc _ _ _).symm.trans (congrArg (· ||| z) (join x y (by omega)))
@[cm_val] theorem join8_16 (x : BitVec 8) (y : BitVec 16) :
    x.setWidth 32 ||| y.setWidth 32 <<< 8 = (y ++ x : BitVec 24).setWidth 32 := join x y (by omega)
@[cm_val] theorem join8_16' (x : BitVec 8) (y : BitVec 16) :
    y.setWidth 32 <<< 8 ||| x.setWidth 32 = (y ++ x : BitVec 24).setWidth 32 := (BitVec.or_comm _ _).trans (join x y (by omega))
@[cm_val] theorem joina8_16 (x : BitVec 8) (y : BitVec 16) :
    x.setWidth 32 + y.setWidth 32 <<< 8 = (y ++ x : BitVec 24).setWidth 32 := (join_add x y).trans (join x y (by omega))
@[cm_val] theorem joina8_16' (x : BitVec 8) (y : BitVec 16) :
    y.setWidth 32 <<< 8 + x.setWidth 32 = (y ++ x : BitVec 24).setWidth 32 := (BitVec.add_comm _ _).trans ((join_add x y).trans (join x y (by omega)))
@[cm_val] theorem joino8_16 (x : BitVec 8) (y : BitVec 16) (z : Word) :
    z ||| x.setWidth 32 ||| y.setWidth 32 <<< 8 = z ||| (y ++ x : BitVec 24).setWidth 32 := (BitVec.or_assoc _ _ _).trans (congrArg (z ||| ·) (join x y (by omega)))
@[cm_val] theorem joinr8_16 (x : BitVec 8) (y : BitVec 16) (z : Word) :
    x.setWidth 32 ||| (y.setWidth 32 <<< 8 ||| z) = (y ++ x : BitVec 24).setWidth 32 ||| z := (BitVec.or_assoc _ _ _).symm.trans (congrArg (· ||| z) (join x y (by omega)))

@[cm_val] theorem low_app {m k : Nat} (x : BitVec m) (y : BitVec k) : (y ++ x).setWidth m = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_append, hi]

@[cm_val] theorem ite_eq_lit {w : Nat} (p : Prop) [Decidable p] (a b : BitVec w) (k : Nat) :
    ((if p then a else b) = BitVec.ofNat w k) = ((p ∧ a = BitVec.ofNat w k) ∨ (¬ p ∧ b = BitVec.ofNat w k)) := by
  by_cases h : p <;> simp [h]

@[cm_val] theorem subFlags_c (a b r : Word) : (subFlags a b r).c = decide (b ≤ a) := rfl
@[cm_val] theorem logicFlags_c (f : Flags) (c : Bool) (r : Word) : (logicFlags f c r).c = c := rfl
@[cm_val] theorem addFlags_c (a b r : Word) (c : Bool) : (addFlags a b c r).c = decide (2 ^ 32 ≤ a.toNat + b.toNat + c.toNat) := rfl
@[cm_val] theorem sbcFlags_c (a b r : Word) (c : Bool) : (sbcFlags a b c r).c = decide (b.toNat + (!c).toNat ≤ a.toNat) := rfl
@[cm_val] theorem ite_c (p : Prop) [Decidable p] (f g : Flags) : (if p then f else g).c = if p then f.c else g.c := by split <;> rfl
/-- Aligned addresses of a segment. -/
theorem align_and {b : Word} {t : Nat} (hb : (b.toNat + t) % 8 = 0) (ht : t % 8 = 0) (k : Nat) :
    (k % 4 = 0 → (b + BitVec.ofNat 32 k) &&& 0xFFFFFFFC#32 = b + BitVec.ofNat 32 k) ∧
    (k % 8 = 0 → (b + BitVec.ofNat 32 k) &&& 0xFFFFFFF8#32 = b + BitVec.ofNat 32 k) ∧
    (k % 4 = 0 → (b + BitVec.ofNat 32 k) &&& 3#32 = 0#32) ∧
    ((b + BitVec.ofNat 32 k) &&& 7#32 = BitVec.ofNat 32 (k % 8)) := by
  have hi (n : Nat) (hn : n < 32) (x : Word) (h : x.toNat % 2 ^ n = 0) : x &&& (BitVec.allOnes 32 <<< n) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
    by_cases h1 : i < n
    · have : x.getLsbD i = false := by
        have := Nat.testBit_mod_two_pow x.toNat n i
        rw [h] at this; simp only [h1, decide_true, Bool.true_and, Nat.zero_testBit] at this
        exact this.symm
      simp [this]
    · simp [h1, show i - n < 32 by omega]
  have lo (n : Nat) (hn : n < 32) (x : Word) : x &&& BitVec.ofNat 32 (2 ^ n - 1) = BitVec.ofNat 32 (x.toNat % 2 ^ n) := by
    apply BitVec.eq_of_toNat_eq
    have : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hn
    have h0 := Nat.pos_of_ne_zero (n := 2 ^ n) (by simp)
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ n - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := x.toNat % 2 ^ n)]
    have := Nat.mod_lt x.toNat h0; omega
  have hs : (b + BitVec.ofNat 32 k).toNat % 8 = k % 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨fun h => hi 2 (by omega) _ (by omega), fun h => hi 3 (by omega) _ (by omega), fun h => ?_, ?_⟩
  · have := lo 2 (by omega) (b + BitVec.ofNat 32 k); simp only [show 2 ^ 2 = 4 from rfl] at this; rw [this]
    rw [show (b + BitVec.ofNat 32 k).toNat % 4 = 0 by omega]
  · have := lo 3 (by omega) (b + BitVec.ofNat 32 k); simp only [show 2 ^ 3 = 8 from rfl] at this; rw [this, hs]

section
variable (x : Word)
theorem toNat_lo (n : Nat) (h : n < 32) : (x &&& BitVec.ofNat 32 (2 ^ n - 1)).toNat = x.toNat % 2 ^ n := by
  have : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) h
  have h0 := Nat.pos_of_ne_zero (n := 2 ^ n) (by simp)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ n - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod]
theorem toNat_m1 : (x &&& 1#32).toNat = x.toNat % 2 := toNat_lo x 1 (by omega)
theorem toNat_m3 : (x &&& 3#32).toNat = x.toNat % 4 := toNat_lo x 2 (by omega)
theorem toNat_m7 : (x &&& 7#32).toNat = x.toNat % 8 := toNat_lo x 3 (by omega)
theorem toNat_m15 : (x &&& 15#32).toNat = x.toNat % 16 := toNat_lo x 4 (by omega)
theorem toNat_m31 : (x &&& 31#32).toNat = x.toNat % 32 := toNat_lo x 5 (by omega)
theorem toNat_m63 : (x &&& 63#32).toNat = x.toNat % 64 := toNat_lo x 6 (by omega)
theorem toNat_m2147483647 : (x &&& 2147483647#32).toNat = x.toNat % 2147483648 := toNat_lo x 31 (by omega)
theorem toNat_m127 : (x &&& 127#32).toNat = x.toNat % 128 := toNat_lo x 7 (by omega)
end

theorem toNat_up' {w n : Nat} (x : BitVec w) (h : w ≤ n) : (x.setWidth n).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))]
theorem toNat_pair' (hi lo : Word) : (hi ++ lo : BitVec 64).toNat = hi.toNat * 4294967296 + lo.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]

theorem field0 (n k : Nat) : n / 1 % k * 1 = n % k := by simp
theorem toNat_field {w : Nat} (x : BitVec w) (a b : Nat) (h : a + b ≤ w) :
    (x &&& BitVec.ofNat w ((2 ^ a - 1) * 2 ^ b)).toNat = x.toNat / 2 ^ b % 2 ^ a * 2 ^ b := by
  have hlt : (2 ^ a - 1) * 2 ^ b < 2 ^ w := by
    have h1 : (2 ^ a - 1) * 2 ^ b < 2 ^ a * 2 ^ b :=
      Nat.mul_lt_mul_of_pos_right (by have := Nat.two_pow_pos a; omega) (Nat.two_pow_pos b)
    rw [← Nat.pow_add] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h1 : b ≤ i
  · simp [h1, Nat.sub_add_cancel h1, Bool.and_comm]
  · simp [h1]
theorem toNat_ror (x : Word) (r : Nat) (h : r < 32) :
    (x.rotateRight r).toNat = x.toNat / 2 ^ r + x.toNat % 2 ^ r * 2 ^ (32 - r) := by
  have hx := x.isLt
  have hp : 2 ^ r * 2 ^ (32 - r) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
  have hd : x.toNat / 2 ^ r < 2 ^ (32 - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), Nat.mul_comm, hp]; exact hx
  have e : (x.rotateRight r).toNat = x.toNat % 2 ^ r * 2 ^ (32 - r) + x.toNat / 2 ^ r := by
    rw [BitVec.rotateRight_def, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    have e1 : x.toNat * 2 ^ (32 - r) % 2 ^ 32 = x.toNat % 2 ^ r * 2 ^ (32 - r) := by
      rw [← hp, Nat.mul_mod_mul_right]
    rw [e1, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hd]
  rw [e, Nat.add_comm]
theorem ext_low {k m s l : Nat} (y : BitVec k) (x : BitVec m) (h : s + l ≤ m) : (y ++ x).extractLsb' s l = x.extractLsb' s l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]; rw [ite_eq_left (by omega)]
theorem ext_high {k m s l : Nat} (y : BitVec k) (x : BitVec m) (h : m ≤ s) : (y ++ x).extractLsb' s l = y.extractLsb' (s - m) l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  rw [ite_eq_right (by omega)]; congr 1; omega
theorem ext_all {m : Nat} (x : BitVec m) : x.extractLsb' 0 m = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
theorem ext_up {w n s l : Nat} (x : BitVec w) (h : s + l ≤ n) : (x.setWidth n).extractLsb' s l = x.extractLsb' s l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', hi, show s + i < n by omega]
attribute [cm_val] BitVec.setWidth_and BitVec.setWidth_or BitVec.setWidth_xor
attribute [cm_val] ext_low ext_high ext_all ext_up
@[cm_val] theorem ext_shr {w s l r : Nat} (x : BitVec w) : (x >>> r).extractLsb' s l = x.extractLsb' (r + s) l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', hi, Nat.add_assoc]
theorem set_low (x : Word) : x.setWidth 8 = x.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi]
theorem ofNat_byte (n : Nat) (x : Byte) (h : n % 256 = x.toNat) : BitVec.ofNat 8 n = x := by
  apply BitVec.eq_of_toNat_eq; simpa using h

theorem set_app {k m n : Nat} (y : BitVec k) (x : BitVec m) (h : n ≤ m) : (y ++ x).setWidth n = x.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]; rw [ite_eq_left (by omega)]
theorem shr_app' {k m r : Nat} (y : BitVec k) (x : BitVec m) (h : k + m ≤ 32) (hr : m ≤ r) :
    ((y ++ x).setWidth 32) >>> r = (y.setWidth 32) >>> (r - m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  rw [ite_eq_right (by omega), show r - m + i = r + i - m by omega]
  by_cases h1 : r + i < 32
  · simp [h1, show r + i - m < 32 by omega]
  · simp only [h1, decide_false, Bool.false_and]; symm; rw [BitVec.getLsbD_of_ge y _ (by omega), Bool.and_false]
theorem shr_self (a : Word) (r : Nat) : a >>> r = (a.setWidth 32) >>> r := by rw [BitVec.setWidth_eq]

theorem mul_bound {m n : Nat} (x : BitVec m) (y : BitVec n) : x.toNat * y.toNat ≤ (2 ^ m - 1) * (2 ^ n - 1) :=
  Nat.mul_le_mul (Nat.le_sub_one_of_lt x.isLt) (Nat.le_sub_one_of_lt y.isLt)
theorem toNat_ite {w : Nat} (p : Prop) [Decidable p] (a b : BitVec w) : (if p then a else b).toNat = if p then a.toNat else b.toNat := by
  split <;> rfl

theorem zero_ne (x : Word) : (0 = x) = (x = 0#32) := propext eq_comm
theorem lit_eq (k : Nat) (x : Word) : (BitVec.ofNat 32 k = x) = (x = BitVec.ofNat 32 k) := propext eq_comm

theorem and_mask {n : Nat} (x : Word) (h : n < 32) : x &&& BitVec.ofNat 32 (2 ^ n - 1) = (x.setWidth n).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) h
  have := Nat.pos_of_ne_zero (n := 2 ^ n) (by simp)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ n - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := Nat.mod_lt x.toNat (show 2 ^ n > 0 by omega)
  rw [Nat.mod_eq_of_lt (a := x.toNat % 2 ^ n) (by omega)]
@[cm_val] theorem and_ff (x : Word) : x &&& 0xFF#32 = (x.setWidth 8).setWidth 32 := and_mask x (n := 8) (by decide)
@[cm_val] theorem and_ffff (x : Word) : x &&& 0xFFFF#32 = (x.setWidth 16).setWidth 32 := and_mask x (n := 16) (by decide)
theorem and_1 (x : Word) : x &&& 1#32 = (x.setWidth 1).setWidth 32 := and_mask x (n := 1) (by decide)
theorem and_1' (x : Word) : 1#32 &&& x = (x.setWidth 1).setWidth 32 := by rw [BitVec.and_comm]; exact and_1 x
@[cm_val] theorem and_ff' (x : Word) : 0xFF#32 &&& x = (x.setWidth 8).setWidth 32 := by rw [BitVec.and_comm]; exact and_ff x

@[cm_val] theorem setWidth_low {w n : Nat} (x : BitVec w) (h : w ≤ n) : (x.setWidth n).setWidth w = x := by
  apply BitVec.eq_of_toNat_eq
  have h1 := x.isLt; have := Nat.pow_le_pow_right (n := 2) (by omega) h
  simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt h1]
@[cm_val] theorem setWidth_up {w n k : Nat} (x : BitVec w) (h : w ≤ n) : (x.setWidth n).setWidth k = x.setWidth k := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt; have := Nat.pow_le_pow_right (n := 2) (by omega) h
  simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega)]
@[cm_val] theorem extract_setWidth_low {w n : Nat} (x : BitVec w) (h : w ≤ n) : (x.setWidth n).extractLsb' 0 w = x := by
  have e : (x.setWidth n).extractLsb' 0 w = (x.setWidth n).setWidth w := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]
  rw [e]; exact setWidth_low x h

attribute [cm_val] BitVec.setWidth_eq BitVec.and_self BitVec.or_self BitVec.and_zero BitVec.zero_and BitVec.or_zero BitVec.zero_or
  BitVec.xor_zero BitVec.zero_xor BitVec.xor_self BitVec.shiftLeft_zero BitVec.ushiftRight_zero BitVec.sshiftRight_zero
  BitVec.add_zero BitVec.zero_add BitVec.mul_one BitVec.one_mul BitVec.mul_zero BitVec.zero_mul BitVec.sub_zero
  BitVec.extractLsb'_append_eq_left BitVec.extractLsb'_append_eq_right
  decide_eq_true_eq Bool.not_eq_true' decide_eq_false_iff_not Bool.not_eq_true Bool.not_eq_false Bool.not_not
  Bool.and_eq_true Bool.or_eq_true Bool.not_true Bool.not_false ite_true ite_false ite_self beq_iff_eq bne_iff_ne
  Bool.true_and Bool.and_true Bool.false_and Bool.and_false Bool.or_true Bool.true_or Bool.or_false Bool.false_or
  not_true_eq_false not_false_eq_true ne_eq eq_self
  Decidable.not_not and_self true_and and_true false_and and_false or_true true_or or_false false_or
  decide_true decide_false beq_self_eq_true Bool.decide_eq_true Bool.false_eq_true Bool.decide_eq_false
  Nat.mod_mod

end CortexM.Prove

namespace CortexM.Prove
open Lean Meta Simp CortexM.Machine

/-! ### Sums -/

structure LinSt where
  atoms : Array Expr := #[]

def wordLit (n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit n)

def wordLit? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``BitVec.ofNat 2 then
    match e.appFn!.appArg!.nat?, e.appArg!.nat? with
    | some w, some n => some (n % 2 ^ w)
    | _, _ => none
  else if e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appFn!.appArg!.isConstOf ``Word then
    e.appFn!.appArg!.rawNatLit?.map (· % 2 ^ 32)
  else if e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appFn!.appArg!.isAppOf ``BitVec then
    match e.appFn!.appFn!.appArg!.appArg!.nat?, e.appFn!.appArg!.rawNatLit? with
    | some w, some n => some (n % 2 ^ w)
    | _, _ => none
  else none

/-- Deep term, and its coefficients (constant, atoms). -/
partial def parseLin (e : Expr) : StateM LinSt Expr := do
  if let some n := wordLit? e then return mkApp (mkConst ``Lin.lit) (mkNatLit n)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return mkApp2 (mkConst ``Lin.add) (← parseLin a) (← parseLin b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return mkApp2 (mkConst ``Lin.sub) (← parseLin a) (← parseLin b)
  | (``Neg.neg, #[_, _, a]) => return mkApp (mkConst ``Lin.neg) (← parseLin a)
  | (``Complement.complement, #[_, _, a]) => return mkApp (mkConst ``Lin.not) (← parseLin a)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    if let some n := wordLit? a then return mkApp2 (mkConst ``Lin.mul) (← parseLin b) (mkNatLit n)
    else atom e
  | _ => atom e
where
  atom (e : Expr) : StateM LinSt Expr := do
    let s ← get
    match s.atoms.findIdx? (· == e) with
    | some i => return mkApp (mkConst ``Lin.atom) (mkNatLit i)
    | none => set { atoms := s.atoms.push e : LinSt }; return mkApp (mkConst ``Lin.atom) (mkNatLit s.atoms.size)

partial def polyOf (e : Expr) (n : Nat) : Array Nat :=
  let m := 2 ^ 32
  let z := Array.replicate (n + 1) 0
  let nat (e : Expr) := e.rawNatLit?.getD (e.nat?.getD 0)
  match e.getAppFnArgs with
  | (``Lin.atom, #[i]) => z.set! (nat i + 1) 1
  | (``Lin.lit, #[k]) => z.set! 0 (nat k)
  | (``Lin.add, #[a, b]) => Array.zipWith (fun x y => (x + y) % m) (polyOf a n) (polyOf b n)
  | (``Lin.sub, #[a, b]) => Array.zipWith (fun x y => (x + (m - y)) % m) (polyOf a n) (polyOf b n)
  | (``Lin.neg, #[a]) => (polyOf a n).map fun x => (m - x) % m
  | (``Lin.not, #[a]) => let p := (polyOf a n).map fun x => (m - x) % m; p.set! 0 ((p[0]! + m - 1) % m)
  | (``Lin.mul, #[a, k]) => (polyOf a n).map fun x => x * nat k % m
  | _ => z

def wordTy : Expr := mkApp (mkConst ``BitVec) (mkNatLit 32)
def wBin (inst op : Name) (hop : Name) (a b : Expr) : Expr :=
  mkApp6 (mkConst hop [0, 0, 0]) wordTy wordTy wordTy
    (mkApp2 (mkConst inst [0]) wordTy (mkApp (mkConst op) (mkNatLit 32))) a b
def wAdd (a b : Expr) : Expr := wBin ``instHAdd ``BitVec.instAdd ``HAdd.hAdd a b
def wSub (a b : Expr) : Expr := wBin ``instHSub ``BitVec.instSub ``HSub.hSub a b
def wMul (a b : Expr) : Expr := wBin ``instHMul ``BitVec.instMul ``HMul.hMul a b
def wNeg (a : Expr) : Expr := mkApp3 (mkConst ``Neg.neg [0]) wordTy (mkApp (mkConst ``BitVec.instNeg) (mkNatLit 32)) a

/-- Canonical sum: atoms with small coefficients, then those that are subtracted, constant last. `first`: this atom goes
in front and is left out of the parentheses. -/
def buildLin (atoms : Array Expr) (p : Array Nat) : Expr := Id.run do
  let m := 2 ^ 32
  let order := (Array.range atoms.size).qsort fun i j => Expr.lt atoms[i]! atoms[j]!
  let mut acc : Option Expr := none
  for i in order do
    let c := p[i + 1]!
    if c != 0 && c < 2 ^ 31 then
      let t := if c == 1 then atoms[i]! else wMul (wordLit c) atoms[i]!
      acc := some (match acc with | none => t | some a => wAdd a t)
  let mut k := p[0]!
  for i in order do
    let c := p[i + 1]!
    if c ≥ 2 ^ 31 then
      let c := m - c
      let t := if c == 1 then atoms[i]! else wMul (wordLit c) atoms[i]!
      match acc with
      | none => if k == 0 then acc := some (wNeg t) else acc := some (wSub (wordLit k) t); k := 0
      | some a => acc := some (wSub a t)
  match acc with
  | none => return wordLit k
  | some a => return if k == 0 then a else wAdd a (wordLit k)

/-- The outermost subterms of `e` that are in `cand`. -/
partial def occurring (cand : Std.HashSet ExprStructEq) (e : Expr) : Array Expr :=
  ((go e).run ({}, #[])).2.2
where
  go (e : Expr) : StateM (Std.HashSet ExprStructEq × Array Expr) Unit := do
    match e with
    | .app .. =>
      if (← get).1.contains ⟨e⟩ then return
      modify fun s => (s.1.insert ⟨e⟩, s.2)
      if cand.contains ⟨e⟩ then modify fun s => (s.1, s.2.push e) else goApp e
    | .lam _ d b _ | .forallE _ d b _ => go d; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => return
  goApp (e : Expr) : StateM (Std.HashSet ExprStructEq × Array Expr) Unit := do
    match e with
    | .app f a => goApp f; go a
    | e => go e

/-- Work on `raw` with the values `vals` replaced by variables: `mk` gives `new` and a proof of `raw = new` there.
The kernel then never has to look inside a value, where a condition on unknown words could make evaluation explode. -/
def absEq {m : Type → Type} [Monad m] [MonadControlT MetaM m] [MonadLiftT MetaM m] (vals : Array Expr) (raw : Expr)
    (mk : (Expr → Expr) → Expr → m (Expr × Expr)) : m (Expr × Expr) := do
  let mut seen : Std.HashMap ExprStructEq Nat := {}
  let mut vs := #[]
  let mut cand : Std.HashSet ExprStructEq := {}
  for v in vals do unless v.isFVar do cand := cand.insert ⟨v⟩
  -- only the values that occur
  for v in occurring cand raw do
    if seen.contains ⟨v⟩ then continue
    seen := seen.insert ⟨v⟩ vs.size; vs := vs.push v
  let seen' := seen
  let decls : Array (Name × (Array Expr → m Expr)) := vs.mapIdx fun i v =>
    (Name.mkSimple s!"v{i}", fun _ => liftM (inferType v : MetaM Expr))
  let vs' := vs
  withLocalDeclsD decls fun xs => do
    let sub (e : Expr) := e.replace fun t => if t.isApp then (seen'[(⟨t⟩ : ExprStructEq)]?).map (xs[·]!) else none
    let raw' := sub raw
    let (new', pf) ← mk sub raw'
    let r : Expr × Expr ← liftM (do
      let body := mkApp4 (mkConst ``eqHint) (← inferType new') raw' new' pf
      return (new'.replaceFVars xs vs', mkAppN (← mkLambdaFVars xs body) vs') : MetaM (Expr × Expr))
    return r

/-- Proof that two sums are equal, if they are. -/
def linEq? (a b : Expr) : MetaM (Option Expr) := do
  let ((la, lb), s) := (do let x ← parseLin a; let y ← parseLin b; return (x, y) : StateM LinSt (Expr × Expr)).run {}
  if polyOf la s.atoms.size != polyOf lb s.atoms.size then return none
  let vals := s.atoms.filter (·.isApp)
  let (_, h) ← absEq (m := MetaM) vals a fun sub _ => do
    let ρ ← mkListLit wordTy (s.atoms.map sub).toList
    return (sub b, mkApp4 (mkConst ``Lin.eq) ρ la lb (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)))
  return some h

def linNorm (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let (l, s) := (parseLin e).run {}
  let e' := buildLin s.atoms (polyOf l s.atoms.size)
  if e' == e then return none
  let some h ← linEq? e e' | return none
  return some (e', h)

simproc_decl linAdd ((_ + _ : BitVec 32)) := fun e => do
  let some (e', h) ← linNorm e | return .continue
  return .done { expr := e', proof? := h }
simproc_decl linSub ((_ - _ : BitVec 32)) := fun e => do
  let some (e', h) ← linNorm e | return .continue
  return .done { expr := e', proof? := h }
simproc_decl linNeg ((-_ : BitVec 32)) := fun e => do
  let some (e', h) ← linNorm e | return .continue
  return .done { expr := e', proof? := h }

/-! A bitwise or is 0 when all parts are. -/
section
variable {w s n : Nat} (x y : BitVec w)
theorem or_zero : (x ||| y = 0#w) = (x = 0#w ∧ y = 0#w) := by simp
theorem or_zero' : (0#w = x ||| y) = (x = 0#w ∧ y = 0#w) := (propext eq_comm).trans (or_zero x y)
theorem ext_or_zero : ((x ||| y).extractLsb' s n = 0#n) = (x.extractLsb' s n = 0#n ∧ y.extractLsb' s n = 0#n) := by
  rw [show (x ||| y).extractLsb' s n = x.extractLsb' s n ||| y.extractLsb' s n by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi], or_zero]
theorem ext_or_zero' : (0#n = (x ||| y).extractLsb' s n) = (x.extractLsb' s n = 0#n ∧ y.extractLsb' s n = 0#n) := (propext eq_comm).trans (ext_or_zero x y)
theorem bit_one (z : BitVec 1) : (z = 1#1) = ¬ z = 0#1 := by
  rcases BitVec.eq_zero_or_eq_one z with h | h <;> subst h <;> simp
theorem ext_or_one : ((x ||| y).extractLsb' s 1 = 1#1) = ¬ (x.extractLsb' s 1 = 0#1 ∧ y.extractLsb' s 1 = 0#1) := by rw [bit_one, ext_or_zero]
theorem ext_or_one' : (1#1 = (x ||| y).extractLsb' s 1) = ¬ (x.extractLsb' s 1 = 0#1 ∧ y.extractLsb' s 1 = 0#1) := (propext eq_comm).trans (ext_or_one x y)
end

/-- `y ++ x` with its widths (of `y`, of `x`). -/
def appParts? (e : Expr) : Option (Nat × Nat × Expr × Expr) := do
  let #[a, b, _, _, y, x] := e.getAppArgs | none
  guard (e.isAppOf ``HAppend.hAppend)
  guard (a.isAppOf ``BitVec && b.isAppOf ``BitVec)
  return (← a.appArg!.nat?, ← b.appArg!.nat?, y, x)

def leDec (a b : Nat) : MetaM Expr := do
  return mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit a) (mkNatLit b) (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))

/-- A bit field that lies in one part of an append. -/
simproc_decl extApp (BitVec.extractLsb' _ _ _) := fun e => do
  let_expr BitVec.extractLsb' _ s l a := e | return .continue
  let (some s, some l) := (s.nat?, l.nat?) | return .continue
  let some (k, m, y, x) := appParts? a | return .continue
  if s + l ≤ m then
    let new := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit m) (mkNatLit s) (mkNatLit l) x
    let h := mkAppN (mkConst ``ext_low) #[mkNatLit k, mkNatLit m, mkNatLit s, mkNatLit l, y, x, ← leDec (s + l) m]
    return .visit { expr := new, proof? := some (← mkExpectedTypeHint h (← mkEq e new)) }
  if m ≤ s then
    let new := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit k) (mkNatLit (s - m)) (mkNatLit l) y
    let h := mkAppN (mkConst ``ext_high) #[mkNatLit k, mkNatLit m, mkNatLit s, mkNatLit l, y, x, ← leDec m s]
    return .visit { expr := new, proof? := some (← mkExpectedTypeHint h (← mkEq e new)) }
  return .continue

/-- The low part of an append by truncation. -/
simproc_decl setApp (BitVec.setWidth _ _) := fun e => do
  let_expr BitVec.setWidth _ n a := e | return .continue
  let some n := n.nat? | return .continue
  let some (k, m, y, x) := appParts? a | return .continue
  if n ≤ m then
    let new := mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit m) (mkNatLit n) x
    let h := mkAppN (mkConst ``set_app) #[mkNatLit k, mkNatLit m, mkNatLit n, y, x, ← leDec n m]
    return .visit { expr := new, proof? := some (← mkExpectedTypeHint h (← mkEq e new)) }
  return .continue

/-- Number of an append. -/
simproc_decl natApp (BitVec.toNat _) := fun e => do
  let_expr BitVec.toNat _ a := e | return .continue
  let some (k, m, y, x) := appParts? a | return .continue
  let new ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[mkApp2 (mkConst ``BitVec.toNat) (mkNatLit k) y, mkNatLit (2 ^ m)],
    mkApp2 (mkConst ``BitVec.toNat) (mkNatLit m) x]
  let h := mkAppN (mkConst ``toNat_app) #[mkNatLit m, mkNatLit k, x, y]
  return .visit { expr := new, proof? := some (← mkExpectedTypeHint h (← mkEq e new)) }

theorem bit_low {k m i : Nat} (y : BitVec k) (x : BitVec m) (h : i < m) : (y ++ x).getLsbD i = x.getLsbD i := by
  rw [BitVec.getLsbD_append]; simp [h]
theorem bit_high {k m i : Nat} (y : BitVec k) (x : BitVec m) (h : m ≤ i) : (y ++ x).getLsbD i = y.getLsbD (i - m) := by
  rw [BitVec.getLsbD_append]; simp [Nat.not_lt.2 h]
/-- A bit of an append. -/
simproc_decl bitApp (BitVec.getLsbD _ _) := fun e => do
  let_expr BitVec.getLsbD _ a i := e | return .continue
  let some n := i.nat? | return .continue
  let some (k, m, y, x) := appParts? a | return .continue
  let (h, new) ← if n < m then
      pure (mkAppN (mkConst ``bit_low) #[mkNatLit k, mkNatLit m, i, y, x, ← mkDecideProof (← mkAppM ``LT.lt #[i, mkNatLit m])],
        mkApp3 (mkConst ``BitVec.getLsbD) (mkNatLit m) x i)
    else pure (mkAppN (mkConst ``bit_high) #[mkNatLit k, mkNatLit m, i, y, x, ← leDec m n],
        mkApp3 (mkConst ``BitVec.getLsbD) (mkNatLit k) y (mkNatLit (n - m)))
  return .visit { expr := new, proof? := some (← mkExpectedTypeHint h (← mkEq e new)) }

/-- A bit of a literal. -/
simproc_decl bitLit (BitVec.getLsbD _ _) := fun e => do
  let_expr BitVec.getLsbD _ a i := e | return .continue
  let some n := i.nat? | return .continue
  let some ⟨_, v⟩ ← getBitVecValue? a | return .continue
  let r := toExpr (v.toNat.testBit n)
  return .done { expr := r, proof? := some (← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) r) (← mkEq e r)) }

/-- An append as a word, shifted right. -/
simproc_decl shrApp (_ >>> _) := fun e => do
  let_expr HShiftRight.hShiftRight _ _ _ _ a r := e | return .continue
  let some r := r.nat? | return .continue
  let_expr BitVec.setWidth w n b := a | 
    let some (k, m, y, x) := appParts? a | return .continue
    if k + m != 32 || r < m then return .continue
    let new ← mkAppM ``HShiftRight.hShiftRight #[mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit k) (mkNatLit 32) y, mkNatLit (r - m)]
    let h := mkAppN (mkConst ``shr_app') #[mkNatLit k, mkNatLit m, mkNatLit r, y, x, ← leDec (k + m) 32, ← leDec m r]
    return .visit { expr := new, proof? := some (← mkExpectedTypeHint (← mkEqTrans (← mkExpectedTypeHint (← mkAppM ``shr_self #[a, mkNatLit r]) (← mkEq e (← mkAppM ``HShiftRight.hShiftRight #[mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit 32) (mkNatLit 32) a, mkNatLit r]))) h) (← mkEq e new)) }
  let _ := w
  if n.nat? != some 32 then return .continue
  let some (k, m, y, x) := appParts? b | return .continue
  if k + m > 32 || r < m then return .continue
  let new ← mkAppM ``HShiftRight.hShiftRight #[mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit k) (mkNatLit 32) y, mkNatLit (r - m)]
  let h := mkAppN (mkConst ``shr_app') #[mkNatLit k, mkNatLit m, mkNatLit r, y, x, ← leDec (k + m) 32, ← leDec m r]
  return .visit { expr := new, proof? := some (← mkExpectedTypeHint h (← mkEq e new)) }

/-- A literal factor goes first. The kernel unfolds a product by its second factor, which must not be a large number. -/
simproc_decl litFirst ((_ * _ : BitVec _)) := fun e => do
  let_expr HMul.hMul _ _ _ _ a b := e | return .continue
  if (← getBitVecValue? b).isSome && (← getBitVecValue? a).isNone then
    let h ← mkAppM ``BitVec.mul_comm #[a, b]
    let some (_, _, r) := (← inferType h).eq? | return .continue
    return .visit { expr := r, proof? := some h }
  return .continue
simproc_decl litFirstNat ((_ * _ : Nat)) := fun e => do
  let_expr HMul.hMul _ _ _ _ a b := e | return .continue
  let la := (← getNatValue? a).isSome; let lb := (← getNatValue? b).isSome
  if (lb && !la) || (!la && !lb && Expr.lt b a) then
    let h ← mkAppM ``Nat.mul_comm #[a, b]
    let some (_, _, r) := (← inferType h).eq? | return .continue
    return .visit { expr := r, proof? := some h }
  return .continue

/-- Sign bit of a literal. -/
simproc_decl msbLit (BitVec.msb _) := fun e => do
  let_expr BitVec.msb w x := e | return .continue
  let some n := w.nat? | return .continue
  let some ⟨_, v⟩ ← getBitVecValue? x | return .continue
  let r : Bool := v.toNat ≥ 2 ^ (n - 1) && n > 0
  return .done { expr := toExpr r, proof? := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr r) }

/-- The mask of a bit field with literal bounds. -/
simproc_decl maskLit (fieldMask _ _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  match ← quickWhnf (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) e) with
  | .ok r =>
    let some n := r.rawNatLit? <|> r.nat? | return .continue
    let v := wordLit n
    return .done { expr := v, proof? := some (← mkExpectedTypeHint (← mkEqRefl v) (← mkEq e v)) }
  | .error _ => return .continue

theorem and_lits {w : Nat} (x a b c : BitVec w) (h : a &&& b = c) : x &&& a &&& b = x &&& c := by rw [BitVec.and_assoc, h]
/-- Two masks are one. -/
simproc_decl andMasks (_ &&& _ &&& _) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ xa b := e | return .continue
  let_expr HAnd.hAnd _ _ _ _ x a := xa | return .continue
  unless (← inferType x).isAppOf ``BitVec || (← whnfR (← inferType x)).isAppOf ``BitVec do return .continue
  let some ⟨w, v⟩ ← getBitVecValue? b | return .continue
  let some ⟨_, u⟩ ← getBitVecValue? a | return .continue
  let c := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit (u.toNat &&& v.toNat))
  let h ← mkExpectedTypeHint (← mkEqRefl c) (← mkEq (← mkAppM ``HAnd.hAnd #[a, b]) c)
  return .visit { expr := ← mkAppM ``HAnd.hAnd #[x, c], proof? := some (← mkAppM ``and_lits #[x, a, b, c, h]) }

theorem or_mask {w : Nat} (x a b : BitVec w) (h : a &&& b = 0#w) : (x ||| a) &&& b = x &&& b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h ⊢
  generalize x.getLsbD i = p at *; generalize a.getLsbD i = q at *; generalize b.getLsbD i = r at *
  revert h; cases p <;> cases q <;> cases r <;> decide
/-- Bits set outside a mask. -/
simproc_decl orMask ((_ ||| _) &&& _) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ xa b := e | return .continue
  let_expr HOr.hOr _ _ _ _ x a := xa | return .continue
  unless (← whnfR (← inferType x)).isAppOf ``BitVec do return .continue
  let some ⟨w, v⟩ ← getBitVecValue? b | return .continue
  let some ⟨_, u⟩ ← getBitVecValue? a | return .continue
  unless u.toNat &&& v.toNat == 0 do return .continue
  let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit 0)
  let h ← mkExpectedTypeHint (← mkEqRefl z) (← mkEq (← mkAppM ``HAnd.hAnd #[a, b]) z)
  return .visit { expr := ← mkAppM ``HAnd.hAnd #[x, b], proof? := some (← mkAppM ``or_mask #[x, a, b, h]) }

/-- A mask on the left goes to the right. -/
simproc_decl maskRight (_ &&& _) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ a x := e | return .continue
  unless (← whnfR (← inferType x)).isAppOf ``BitVec do return .continue
  if (← getBitVecValue? a).isNone || (← getBitVecValue? x).isSome then return .continue
  return .visit { expr := ← mkAppM ``HAnd.hAnd #[x, a], proof? := some (← mkAppM ``BitVec.and_comm #[a, x]) }

/-- `x &&& mask` as a number, for a mask that is one run of ones. -/
simproc_decl maskNat (BitVec.toNat (_ &&& _)) := fun e => do
  let_expr BitVec.toNat wE a := e | return .continue
  let some w := wE.nat? | return .continue
  let lit? (x : Expr) : MetaM (Option Nat) := return (← getBitVecValue? x).map (·.2.toNat)
  let_expr HAnd.hAnd _ _ _ _ x y := a | return .continue
  let (x, y, flip) := if (← lit? x).isSome then (y, x, true) else (x, y, false)
  let some n ← lit? y | return .continue
  if n == 0 then return .continue
  let mut b := 0
  while n >>> b % 2 == 0 && b < w do b := b + 1
  let m := n >>> b
  let a' := (m + 1).log2
  if 2 ^ a' != m + 1 then return .continue
  let h ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (a' + b), wE])
  let pf ← mkAppM ``toNat_field #[x, mkNatLit a', mkNatLit b, h]
  let nat ← mkAppM ``BitVec.toNat #[x]
  let q ← if b == 0 then pure nat else mkAppM ``HDiv.hDiv #[nat, mkNatLit (2 ^ b)]
  let q ← mkAppM ``HMod.hMod #[q, mkNatLit (2 ^ a')]
  let q ← if b == 0 then pure q else mkAppM ``HMul.hMul #[q, mkNatLit (2 ^ b)]
  let pf ← if flip then mkEqTrans (← mkCongrArg (mkApp (mkConst ``BitVec.toNat) wE) (← mkAppM ``BitVec.and_comm #[y, x])) pf else pure pf
  if b == 0 then
    -- n / 2^0 % k * 2^0
    let pf2 ← mkAppM ``field0 #[nat, mkNatLit (2 ^ a')]
    let some (_, l, _) := (← inferType pf2).eq? | throwError "maskNat"
    return .visit { expr := q, proof? := some (← mkEqTrans (← mkExpectedTypeHint pf (← mkEq e l)) pf2) }
  return .visit { expr := q, proof? := some (← mkExpectedTypeHint pf (← mkEq e q)) }

/-! Quotient and remainder -/
@[cm_val] theorem sub_udiv_mul (x y : Word) : x - x / y * y = x % y := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.div_add_mod x.toNat y.toNat
  have hx := x.isLt
  have hm : x.toNat / y.toNat * y.toNat ≤ x.toNat := Nat.div_mul_le_self ..
  rw [Nat.mul_comm] at h
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod]
  rw [Nat.mod_eq_of_lt (a := x.toNat / y.toNat * y.toNat) (by omega)]
  omega
@[cm_val] theorem sub_sdiv_mul (x y : Word) : x - x.sdiv y * y = x.srem y := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_mul, BitVec.toInt_sdiv, BitVec.toInt_srem]
  simp only [Int.bmod_mul_bmod, Int.sub_bmod_bmod]
  rw [show x.toInt - x.toInt.tdiv y.toInt * y.toInt = x.toInt.tmod y.toInt by have := Int.mul_tdiv_add_tmod x.toInt y.toInt; rw [Int.mul_comm] at this; omega, ← BitVec.toInt_srem]
  exact BitVec.toInt_bmod_cancel ..
theorem sdiv_fact (x y : Word) (h : 0 < y.toInt) :
    (0 ≤ (x.srem y).toInt ∧ (x.srem y).toInt = x.toInt % y.toInt ∧ (x.sdiv y).toInt = x.toInt / y.toInt) ∨
    ((x.srem y).toInt < 0 ∧ (x.srem y).toInt + y.toInt = x.toInt % y.toInt ∧ (x.sdiv y).toInt = x.toInt / y.toInt + 1) := by
  have hne : y ≠ -1#32 := by intro e; subst e; simp at h
  rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (.inr hne), BitVec.toInt_srem]
  have h1 := Int.mul_tdiv_add_tmod x.toInt y.toInt
  have h2 := Int.tmod_lt_of_pos x.toInt h
  have h3 := Int.lt_tmod_of_pos x.toInt h
  generalize x.toInt.tdiv y.toInt = q at *
  generalize x.toInt.tmod y.toInt = r at *
  rw [← h1]
  by_cases hr : 0 ≤ r
  · left
    rw [Int.add_comm, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by omega), Int.emod_eq_of_lt hr h2, Int.ediv_eq_zero_of_lt hr h2]
    omega
  · right
    have e : y.toInt * q + r = (r + y.toInt) + y.toInt * (q - 1) := by rw [Int.mul_sub]; omega
    rw [e, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by omega), Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    omega
theorem word_cancel (x y : Word) : x - (x - y) = y := by
  have hx := x.isLt; have hy := y.isLt
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub]; omega
/-- As `sdiv_fact`, with a bound: a remainder that isn't 0 needs a divisor of at least 2. -/
theorem sdiv_fact' (x y : Word) (h : 0 < y.toInt) :
    (0 ≤ (x.srem y).toInt ∧ (x.srem y).toInt = x.toInt % y.toInt ∧ (x.sdiv y).toInt = x.toInt / y.toInt) ∨
    ((x.srem y).toInt < 0 ∧ (x.srem y).toInt + y.toInt = x.toInt % y.toInt ∧ (x.sdiv y).toInt = x.toInt / y.toInt + 1 ∧ -1073741824 ≤ x.toInt / y.toInt) := by
  rcases sdiv_fact x y h with h1 | ⟨h1, h2, h3⟩
  · exact .inl h1
  · refine .inr ⟨h1, h2, h3, ?_⟩
    have h4 := Int.emod_nonneg x.toInt (show y.toInt ≠ 0 by omega)
    have hx := BitVec.le_toInt x
    simp only [Nat.add_one_sub_one, Int.reducePow] at hx
    have h5 := Int.lt_tmod_of_pos x.toInt h
    rw [← BitVec.toInt_srem] at h5
    refine (Int.le_ediv_iff_mul_le h).2 ?_
    omega
theorem sdiv_mul_eq (x y : Word) : (x.sdiv y * y).toNat = (x - x.srem y).toNat := by
  rw [← sub_sdiv_mul, word_cancel]
theorem udiv_mul_eq (x y : Word) : (x / y * y).toNat = (x - x % y).toNat := by
  rw [← sub_udiv_mul, word_cancel]
@[cm_val] theorem clz5 (x : Word) : x.clz >>> 5 = if x = 0#32 then 1#32 else 0#32 := by
  by_cases h : x = 0#32
  · subst h; rw [ite_eq_left rfl]; decide
  · rw [ite_eq_right h]
    have h1 := (BitVec.clz_lt_iff_ne_zero (x := x)).2 h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have h2 : x.clz.toNat < 32 := by have := BitVec.lt_def.1 h1; simpa using this
    simp; omega
/-- Leading zeros against a power of two. -/
theorem clz_cases (x : Word) (k : Nat) (hk : k ≤ 32) :
    (x.toNat < 2 ^ (32 - k) ∧ k ≤ x.clz.toNat) ∨ (2 ^ (32 - k) ≤ x.toNat ∧ x.clz.toNat < k) := by
  have h1 : x.clz.toNat ≤ 32 := by have := BitVec.clz_le (x := x); simpa [BitVec.le_def] using this
  by_cases h0 : x = 0#32
  · subst h0; left; refine ⟨by simp [Nat.two_pow_pos], ?_⟩
    have : (BitVec.clz 0#32).toNat = 32 := by decide
    omega
  · have hlt : x.toNat < 2 ^ (32 - x.clz.toNat) := by simpa using BitVec.toNat_lt_two_pow_sub_clz (x := x)
    have hge : 2 ^ (32 - x.clz.toNat - 1) ≤ x.toNat := by simpa [Nat.sub_right_comm] using BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (x := x) (by omega) h0
    by_cases h : k ≤ x.clz.toNat
    · exact .inl ⟨Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)), h⟩
    · exact .inr ⟨Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hge, by omega⟩
/-- A word between two neighbouring powers of two has its leading zeros counted. `p` and `q` are the powers as literals. -/
theorem clz_of_range (x : Word) (k p q : Nat) (hk : Nat.ble k 31 = true) (hp : Nat.beq p (2 ^ (31 - k)) = true) (hq : Nat.beq q (2 ^ (32 - k)) = true)
    (h1 : p ≤ x.toNat) (h2 : x.toNat < q) : x.clz.toNat = k := by
  have hk := Nat.le_of_ble_eq_true hk
  rw [Nat.eq_of_beq_eq_true hp] at h1; rw [Nat.eq_of_beq_eq_true hq] at h2
  have a := clz_cases x k (by omega)
  have b := clz_cases x (k + 1) (by omega)
  rw [show 32 - (k + 1) = 31 - k by omega] at b
  omega
theorem clz_of_zero (x : Word) (h : x.toNat < 1) : x.clz.toNat = 32 := by
  have h1 : x.clz.toNat ≤ 32 := by have := BitVec.clz_le (x := x); simpa [BitVec.le_def] using this
  have a := clz_cases x 32 (by omega)
  simp only [Nat.sub_self, Nat.pow_zero] at a
  omega
theorem pair_or (hi lo : Word) : hi.toNat <<< 32 ||| lo.toNat = hi.toNat * 4294967296 + lo.toNat := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]
@[cm_val] theorem beq_word_false (x y : Word) : ((x == y) = false) = ¬ (x = y) := by simp
@[cm_val] theorem beq_word_true (x y : Word) : ((x == y) = true) = (x = y) := by simp
end CortexM.Prove
