import CortexM.Prove.Attr
import CortexM.Prove.Values
/-! Lemmas for contracts: numbers from bytes, slices, lists given by a function of the index. -/
namespace CortexM.Prove
open CortexM.Machine CC2Lean

@[cm_post] theorem toNat_up {w n : Nat} (x : BitVec w) (h : w ≤ n) : (x.setWidth n).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))]
@[cm_post] theorem toNat_pair (hi lo : Word) : (hi ++ lo : BitVec 64).toNat = hi.toNat * 4294967296 + lo.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]
@[cm_post] theorem pair_eq_lit (hi lo : Word) (k : Nat) :
    ((hi ++ lo : BitVec 64) = BitVec.ofNat 64 k) = (hi = BitVec.ofNat 32 (k / 4294967296) ∧ lo = BitVec.ofNat 32 k) := by
  apply propext
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, ← BitVec.toNat_inj, toNat_pair, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := hi.isLt; have := lo.isLt; omega

/-! ### Lists -/

@[cm_post] theorem range_map_length {α} (n : Nat) (f : Nat → α) : ((List.range n).map f).length = n := by simp

/-! A value that may be missing, chosen by a condition. -/
section
variable {α β : Type} {c : Prop} [Decidable c] (a b : Option α)
@[cm_post] theorem ite_getD (d : α) : (if c then a else b).getD d = if c then a.getD d else b.getD d := by split <;> rfl
@[cm_post] theorem ite_eq_none : ((if c then a else b) = none) = if c then a = none else b = none := by split <;> rfl
@[cm_post] theorem ite_isSome : (if c then a else b).isSome = if c then a.isSome else b.isSome := by split <;> rfl
@[cm_post] theorem ite_isNone : (if c then a else b).isNone = if c then a.isNone else b.isNone := by split <;> rfl
@[cm_post] theorem ite_map (f : α → β) : (if c then a else b).map f = if c then a.map f else b.map f := by split <;> rfl
end

theorem getD_ext {l m : List Byte} (h : l.length = m.length) (h' : ∀ j < l.length, l.getD j 0 = m.getD j 0) : l = m := by
  apply List.ext_getElem h
  intro j h1 h2
  have := h' j h1
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

/-- A region afterwards, against a list. -/
theorem region_eq {n : Nat} {f : Nat → Byte} {l : List Byte} (hl : l.length = n) (h : ∀ j < n, f j = l.getD j 0) :
    (List.range n).map f = l := by
  apply getD_ext (by simp [hl])
  intro j hj
  simp only [range_map_length] at hj
  rw [← h j hj]; simp [List.getD_eq_getElem?_getD, hj]

@[cm_post] theorem map_getD_range (l : List Byte) : (List.range l.length).map (fun j => l.getD j 0) = l :=
  region_eq rfl fun _ _ => rfl

@[cm_post] theorem headD_getD (l : List Byte) (d : Byte) : l.headD d = l.getD 0 d := by cases l <;> rfl
theorem splice_len (l new : List Byte) (off : Nat) :
    (splice l off new).length = min off l.length + new.length + (l.length - (off + new.length)) := by simp [splice]; omega
@[cm_post] theorem splice_length {l new : List Byte} {off : Nat} (h : off + new.length ≤ l.length) :
    (splice l off new).length = l.length := by simp [splice]; omega
@[cm_post] theorem slice_length {l : List Byte} {off n : Nat} (h : off + n ≤ l.length) : (slice l off n).length = n := by
  simp [slice]; omega
@[cm_post] theorem bytes_length (n v : Nat) : (bytes n v).length = n := by
  induction n generalizing v <;> simp_all [bytes]

theorem getD_append (l m : List Byte) (j : Nat) :
    (l ++ m).getD j 0 = if j < l.length then l.getD j 0 else m.getD (j - l.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
theorem getD_take (l : List Byte) (n j : Nat) : (l.take n).getD j 0 = if j < n then l.getD j 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]; split <;> rfl
theorem getD_drop (l : List Byte) (n j : Nat) : (l.drop n).getD j 0 = l.getD (n + j) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem getD_splice {l new : List Byte} {off : Nat} (h : off + new.length ≤ l.length) (j : Nat) :
    (splice l off new).getD j 0 = if off ≤ j ∧ j < off + new.length then new.getD (j - off) 0 else l.getD j 0 := by
  simp only [splice, getD_append, getD_take, getD_drop, List.length_append, List.length_take]
  rw [Nat.min_eq_left (by omega)]
  by_cases h1 : j < off
  · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega)]
  · by_cases h2 : j < off + new.length
    · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
theorem getD_slice (l : List Byte) (off n j : Nat) : (slice l off n).getD j 0 = if j < n then l.getD (off + j) 0 else 0 := by
  simp only [slice, getD_take, getD_drop]
theorem getD_bytes (n v j : Nat) : (bytes n v).getD j 0 = if j < n then BitVec.ofNat 8 (v / 256 ^ j) else 0 := by
  induction n generalizing v j with
  | zero => simp [bytes]
  | succ n ih =>
    cases j with
    | zero => simp [bytes]
    | succ j =>
      simp only [bytes, List.getD_cons_succ, ih, Nat.add_lt_add_iff_right, Nat.div_div_eq_div_mul]
      rw [Nat.pow_succ, Nat.mul_comm]
theorem take_getD {l : List Byte} {n : Nat} (h : n ≤ l.length) : l.take n = (List.range n).map fun j => l.getD j 0 := by
  symm; apply region_eq (by simp; omega)
  intro j hj; rw [getD_take, ite_eq_left hj]
theorem getD_replicate (n j : Nat) (b : Byte) : (List.replicate n b).getD j 0 = if j < n then b else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

theorem getD_map_range (n j : Nat) (f : Nat → Byte) : ((List.range n).map f).getD j 0 = if j < n then f j else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
  by_cases h : j < n <;> simp [h]

/-- The same with the default as the final goals have it. -/
theorem getD_map_range' (n j : Nat) (f : Nat → BitVec 8) : ((List.range n).map f).getD j 0#8 = if j < n then f j else 0#8 := getD_map_range n j f

theorem getD_map (l : List Byte) (f : Byte → Byte) (j : Nat) : (l.map f).getD j 0 = if j < l.length then f (l.getD j 0) else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : j < l.length
  · simp [h]
  · simp [h, List.getElem?_eq_none (Nat.not_lt.1 h)]

theorem getD_dropLast (l : List Byte) (j : Nat) : l.dropLast.getD j 0 = if j < l.length - 1 then l.getD j 0 else 0 := by
  rw [List.dropLast_eq_take, getD_take]
theorem getD_cons (a : Byte) (l : List Byte) (j : Nat) : (a :: l).getD j 0 = if j = 0 then a else l.getD (j - 1) 0 := by
  cases j <;> simp
theorem getD_nil (j : Nat) : ([] : List Byte).getD j 0 = 0 := by simp

/-- Contents of a region of a size that is not known. -/
def mout (n : Nat) (m : Mm) : List Byte := (List.range n).map m.get
@[cm_post] theorem mout_base (B : List Byte) : mout B.length (.base fun j => B.getD j 0) = B := map_getD_range B
@[cm_post] theorem mout_length (n m) : (mout n m).length = n := by simp [mout]
theorem mout_eq {n : Nat} {m : Mm} {l : List Byte} (hl : l.length = n) (h : ∀ j < n, m.get j = l.getD j 0) : mout n m = l :=
  region_eq hl h

theorem get_skip {o j : Nat} {s : Size} {v : Word} {m : Mm} {x : Byte} (h : ¬ (o ≤ j ∧ j < o + s.bytes)) (hx : m.get j = x) :
    (Mm.wr o s v m).get j = x := by simp only [Mm.get]; rw [ite_eq_right h]; exact hx

theorem flat_len (w n : Nat) (f : Nat → Nat) : ((List.range n).flatMap fun k => bytes w (f k)).length = w * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [bytes_length, Nat.mul_succ]
theorem getD_flat (w n : Nat) (f : Nat → Nat) (j : Nat) :
    ((List.range n).flatMap fun k => bytes w (f k)).getD j 0 = if j < w * n then (bytes w (f (j / w))).getD (j % w) 0 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, getD_append, flat_len, ih]
    by_cases h : j < w * n
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by rw [Nat.mul_succ]; omega)]
    · rw [ite_eq_right h]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases h2 : j < w * (n + 1)
      · have hw : 0 < w := Nat.pos_of_ne_zero fun e => by simp [e] at h2
        have e : j = w * n + (j - w * n) := by omega
        have hlt : j - w * n < w := by rw [Nat.mul_succ] at h2; omega
        rw [ite_eq_left h2]
        have h3 : j / w = n := by rw [e, Nat.mul_add_div hw, Nat.div_eq_of_lt hlt, Nat.add_zero]
        have h4 : j % w = j - w * n := by conv => lhs; rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        rw [h3, h4]
      · rw [ite_eq_right h2, getD_bytes, ite_eq_right (by rw [Nat.mul_succ] at h2; omega)]

/-- The four bytes of a word, put together again. -/
theorem word_of_bytes (x : Word) : (x.extractLsb' 24 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 0 8 : BitVec 32) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  · by_cases h1 : i < 16
    · simp [h0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h2 : i < 24
      · simp [h0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
      · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

/-! ### First occurrences: what a byte says about `List.idxOf` -/

theorem idxOf_ne {l : List Byte} {c : Byte} {j : Nat} (h : ¬ l.getD j 0 = c) : l.length ≤ l.idxOf c ∨ j ≠ l.idxOf c := by
  by_cases hl : l.idxOf c < l.length
  · refine .inr fun e => h ?_
    subst e
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    exact List.getElem_idxOf hl
  · exact .inl (by omega)
theorem idxOf_ne_zero {l : List Byte} {j : Nat} (h : 1 ≤ (l.getD j 0).toNat) : l.length ≤ l.idxOf 0#8 ∨ j ≠ l.idxOf 0#8 :=
  idxOf_ne fun e => by rw [e] at h; exact absurd h (by decide)
theorem idxOf_le {l : List Byte} {c : Byte} {j : Nat} (h : l.getD j 0 = c) : l.length ≤ j ∨ l.idxOf c ≤ j := by
  by_cases hj : j < l.length
  · refine .inr (Nat.le_of_not_lt fun hlt => ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h
    have := List.not_of_lt_findIdx (p := (· == c)) (xs := l) (i := j) (by simpa [List.idxOf] using hlt)
    simp only [Option.getD_some] at h
    simp [h] at this
  · exact .inl (by omega)

/-! ### Enumeration -/

def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allB n p
theorem allB_spec {p : Nat → Bool} : ∀ n, allB n p = true → ∀ k < n, p k = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [allB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
    · exact allB_spec n h.2 k h'
    · exact h.1
/-- All words of a small width. -/
theorem all_bv {w : Nat} {P : BitVec w → Prop} [DecidablePred P] (h : allB (2 ^ w) (fun k => decide (P (BitVec.ofNat w k))) = true) :
    ∀ x, P x := by
  intro x
  have := allB_spec _ h x.toNat x.isLt
  simpa using this
instance (priority := high) decAll {w : Nat} {P : BitVec w → Prop} [DecidablePred P] : Decidable (∀ x, P x) :=
  if h : allB (2 ^ w) (fun k => decide (P (BitVec.ofNat w k))) = true then .isTrue (all_bv h)
  else .isFalse fun h' => h (by
    have : ∀ n, allB n (fun k => decide (P (BitVec.ofNat w k))) = true := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp only [allB, ih, Bool.and_true]; exact decide_eq_true (h' _)
    exact this _)

end CortexM.Prove
