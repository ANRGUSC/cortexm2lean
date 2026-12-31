/-!
Division by shifting and subtracting, on numbers. Nothing here speaks of a machine.

One register holds the remainder so far in its upper part and the quotient bits in its lower part. Each step doubles it and, if the divisor
fits (shifted to the upper part), subtracts the divisor and sets the lowest bit.
-/
namespace CortexM.Prove

/-- One step, with the shifted divisor `m`. -/
def sub1 (m x : Nat) : Nat := if m ≤ 2 * x + 1 then 2 * x + 1 - m else 2 * x
/-- `k` steps. -/
def subs (m : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => subs m k (sub1 m x)

theorem subs_add (m a b x : Nat) : subs m (a + b) x = subs m b (subs m a x) := by
  induction a generalizing x with
  | zero => simp [subs]
  | succ a ih => rw [Nat.succ_add]; exact ih _

theorem sub1_lt {m x : Nat} (h : x < m) : sub1 m x < m := by
  unfold sub1; split <;> omega
theorem subs_lt {m x : Nat} (k : Nat) (h : x < m) : subs m k x < m := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih => exact ih (sub1_lt h)

/-- The value after `i` steps, in terms of the divisor `e` at the place that has been reached: `m = e * 2 ^ i`. -/
theorem sub1_form {p e r q : Nat} (hq : q < p) :
    sub1 (2 * p * e) (p * r + q) = if e ≤ r then 2 * p * (r - e) + (2 * q + 1) else 2 * p * r + 2 * q := by
  have e1 : 2 * (p * r + q) = 2 * p * r + 2 * q := by rw [Nat.mul_add, Nat.mul_assoc]
  unfold sub1
  rw [e1]
  by_cases h : e ≤ r
  · have h2 : 2 * p * e ≤ 2 * p * r := Nat.mul_le_mul_left _ h
    rw [ite_eq_left (by omega), ite_eq_left h, Nat.mul_sub]; omega
  · have h2 : 2 * p * (r + 1) ≤ 2 * p * e := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h2
    rw [ite_eq_right (by omega), ite_eq_right h]

theorem subs_form (d k n i : Nat) (hd : 0 < d) (h : n < d * 2 ^ (k + i)) :
    subs (d * 2 ^ (k + i)) i n = 2 ^ i * (n % (d * 2 ^ k)) + n / (d * 2 ^ k) := by
  induction i generalizing k with
  | zero => simp only [Nat.add_zero] at h; simp [subs, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
  | succ i ih =>
    have ek : k + (i + 1) = k + 1 + i := by omega
    rw [ek] at h ⊢
    have hE : 0 < d * 2 ^ k := Nat.mul_pos hd (Nat.two_pow_pos k)
    have e2 : d * 2 ^ (k + 1) = d * 2 ^ k * 2 := by rw [Nat.pow_succ, Nat.mul_assoc]
    rw [subs_add, ih (k + 1) h]
    show sub1 _ _ = _
    have hq : n / (d * 2 ^ (k + 1)) < 2 ^ i := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm, Nat.mul_assoc, ← Nat.pow_add]; exact h
    have em : d * 2 ^ (k + 1 + i) = 2 * 2 ^ i * (d * 2 ^ k) := by
      rw [show k + 1 + i = k + i + 1 by omega, Nat.pow_succ, Nat.pow_add]
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    rw [em, e2] at *
    generalize hEE : d * 2 ^ k = e at *
    have hr : n % (e * 2) < 2 * e := by have := Nat.mod_lt n (show 0 < e * 2 by omega); omega
    rw [sub1_form hq]
    have hn := Nat.div_add_mod n (e * 2)
    generalize n / (e * 2) = q at *
    generalize n % (e * 2) = r at *
    have hn' : n = e * (2 * q) + r := by rw [← hn, Nat.mul_assoc]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2]
    by_cases c : e ≤ r
    · have hn2 : n = e * (2 * q + 1) + (r - e) := by rw [hn', Nat.mul_add, Nat.mul_one]; omega
      rw [ite_eq_left c, hn2, Nat.mul_add_mod, Nat.mul_add_div hE, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    · rw [ite_eq_right c, hn', Nat.mul_add_mod, Nat.mul_add_div hE, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]; rfl

/-- All steps: the quotient below, the remainder above. -/
theorem subs_eq (d k n : Nat) (hd : 0 < d) (h : n < d * 2 ^ k) : subs (d * 2 ^ k) k n = 2 ^ k * (n % d) + n / d := by
  have := subs_form d 0 n k hd (by simpa using h)
  simpa using this

end CortexM.Prove
