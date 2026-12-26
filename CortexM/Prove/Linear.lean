import CortexM.Prove.Basic
/-!
Linear arithmetic on words, checked by evaluation: two sums of the same atoms with the same
coefficients modulo 2^32 are equal.
-/
namespace CortexM.Prove
open CortexM.Machine

inductive Lin where
  | atom (i : Nat)
  | lit (n : Nat)
  | add (a b : Lin)
  | sub (a b : Lin)
  | neg (a : Lin)
  | not (a : Lin)
  | mul (a : Lin) (n : Nat)
  | shl (a : Lin) (n : Nat)

def Lin.eval (ρ : List Word) : Lin → Word
  | .atom i => ρ.getD i 0
  | .lit n => BitVec.ofNat 32 n
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .neg a => - a.eval ρ
  | .not a => ~~~ a.eval ρ
  | .mul a n => a.eval ρ * BitVec.ofNat 32 n
  | .shl a n => a.eval ρ <<< n

/-- Constant first, then the coefficients of the atoms. -/
def padd : List Nat → List Nat → List Nat
  | [], q => q
  | a :: p, q => match q with
    | [] => a :: p
    | b :: q => (a + b) % 4294967296 :: padd p q

def pmul (k : Nat) : List Nat → List Nat
  | [] => []
  | a :: p => (k * a) % 4294967296 :: pmul k p

def punit : Nat → List Nat
  | 0 => [1]
  | i + 1 => 0 :: punit i

def Lin.poly : Lin → List Nat
  | .atom i => 0 :: punit i
  | .lit n => [n % 4294967296]
  | .add a b => padd a.poly b.poly
  | .sub a b => padd a.poly (pmul 4294967295 b.poly)
  | .neg a => pmul 4294967295 a.poly
  | .not a => padd [4294967295] (pmul 4294967295 a.poly)
  | .mul a n => pmul (n % 4294967296) a.poly
  | .shl a n => pmul (2 ^ n % 4294967296) a.poly

def pev : List Word → List Nat → Word
  | _, [] => 0
  | [], _ => 0
  | x :: ρ, a :: p => BitVec.ofNat 32 a * x + pev ρ p

theorem ofNat_mod (n : Nat) : BitVec.ofNat 32 (n % 4294967296) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp

theorem pev_nil (ρ) : pev ρ [] = 0 := by cases ρ <;> rfl

theorem pev_add (ρ p q) : pev ρ (padd p q) = pev ρ p + pev ρ q := by
  induction ρ generalizing p q with
  | nil => cases p <;> cases q <;> simp [padd, pev]
  | cons x ρ ih =>
    cases p with
    | nil => simp [padd, pev]
    | cons a p =>
      cases q with
      | nil => simp [padd, pev]
      | cons b q =>
        simp only [padd, pev, ofNat_mod, BitVec.ofNat_add, BitVec.add_mul, ih]
        ac_rfl

theorem pev_mul (ρ k p) : pev ρ (pmul k p) = BitVec.ofNat 32 k * pev ρ p := by
  induction ρ generalizing p with
  | nil => cases p <;> simp [pmul, pev]
  | cons x ρ ih =>
    cases p with
    | nil => simp [pmul, pev]
    | cons a p =>
      simp only [pmul, pev, ofNat_mod, BitVec.ofNat_mul, BitVec.mul_add, ih, BitVec.mul_assoc]

theorem pev_unit (ρ i) : pev ρ (punit i) = ρ.getD i 0 := by
  induction ρ generalizing i with
  | nil => cases i <;> simp [punit, pev]
  | cons x ρ ih => cases i <;> simp [punit, pev, ih, pev_nil]

theorem Lin.poly_eval (ρ : List Word) (e : Lin) : pev (1 :: ρ) e.poly = e.eval ρ := by
  have m1 : ∀ x : Word, BitVec.ofNat 32 4294967295 * x = -x := by
    intro x; have := BitVec.neg_mul 1#32 x; rw [BitVec.one_mul] at this; exact this
  induction e with
  | atom i => simp [poly, pev, pev_unit, eval]
  | lit n => simp only [poly, pev, pev_nil, ofNat_mod, eval]; simp
  | add a b iha ihb => rw [poly, pev_add, iha, ihb, eval]
  | sub a b iha ihb =>
    rw [poly, pev_add, pev_mul, iha, ihb, eval, m1, BitVec.sub_eq_add_neg]
  | neg a ih => rw [poly, pev_mul, ih, eval, m1]
  | not a ih =>
    rw [poly, pev_add, pev_mul, ih, eval, m1, BitVec.not_eq_neg_add]
    simp only [pev, m1, pev_nil, BitVec.add_zero]
    rw [BitVec.add_comm, BitVec.sub_eq_add_neg]; rfl
  | mul a n ih => rw [poly, pev_mul, ih, eval, ofNat_mod, BitVec.mul_comm]
  | shl a n ih =>
    rw [poly, pev_mul, ih, eval, ofNat_mod, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_twoPow]

def allz : List Nat → Bool
  | [] => true
  | b :: q => Nat.beq b 0 && allz q

def peq : List Nat → List Nat → Bool
  | [], q => allz q
  | a :: p, q => match q with
    | [] => Nat.beq a 0 && peq p []
    | b :: q => Nat.beq a b && peq p q

theorem allz_ev : ∀ (ρ q), allz q = true → pev ρ q = 0
  | [], q, _ => by cases q <;> rfl
  | _ :: _, [], _ => rfl
  | x :: ρ, b :: q, h => by
    simp only [allz, Bool.and_eq_true, Nat.beq_eq] at h
    simp [pev, h.1, allz_ev ρ q h.2]

theorem peq_ev : ∀ (ρ p q), peq p q = true → pev ρ p = pev ρ q
  | [], p, q, _ => by cases p <;> cases q <;> rfl
  | ρ, [], q, h => by rw [allz_ev ρ q h, pev_nil]
  | x :: ρ, a :: p, [], h => by
    simp only [peq, Bool.and_eq_true, Nat.beq_eq] at h
    simp [pev, h.1, peq_ev ρ p [] h.2, pev_nil]
  | x :: ρ, a :: p, b :: q, h => by
    simp only [peq, Bool.and_eq_true, Nat.beq_eq] at h
    simp [pev, h.1, peq_ev ρ p q h.2]

theorem Lin.eq (ρ : List Word) (a b : Lin) (h : peq a.poly b.poly = true) : a.eval ρ = b.eval ρ := by
  rw [← poly_eval, ← poly_eval, peq_ev _ _ _ h]

end CortexM.Prove
