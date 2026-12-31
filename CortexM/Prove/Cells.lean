import CortexM.Prove.Loop
/-!
A place in memory that a loop writes again in every iteration, such as a counter that is kept there: after `i` iterations the contents are
those before the loop with one store of `v i` on top. `cell_start` holds before the first iteration, `cell_store` after each one.
-/
namespace CortexM.Prove
open CortexM.Machine

/-- Before the first iteration: the place already holds the value for 0 iterations. -/
theorem cell_start {m : Mm} {o : Nat} {sz : Size} {x : Word} (h : ∀ k < sz.bytes, m.get (o + k) = x.extractLsb' (8 * k) 8) (j : Nat) :
    m.get j = (Mm.wr o sz x m).get j := by
  simp only [Mm.get]
  split
  · rename_i hj
    have := h (j - o) (by omega)
    rwa [show o + (j - o) = j by omega] at this
  · rfl

/-- The store of an iteration replaces the one before. -/
theorem cell_store {m : Mm} {o : Nat} {sz : Size} {x y z : Word} (h : y = z) (j : Nat) :
    (Mm.wr o sz y (.wr o sz x m)).get j = (Mm.wr o sz z m).get j := by
  subst h
  simp only [Mm.get]
  split <;> rfl

/-- The low `w` bits of a count that has not reached `y` are not `y` in the next iteration only if the count stays below `y`. -/
theorem below_of_ne {w : Nat} {i : Word} {y : BitVec w} (hw : w ≤ 32) (h : i.toNat < y.toNat) (hne : ¬ (i + 1#32).setWidth w = y) :
    (i + 1#32).toNat < y.toNat := by
  have hy := y.isLt
  have hp : 2 ^ w ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hw
  have e : (i + 1#32).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simp only [BitVec.toNat_ofNat]; omega)
  have : (i + 1#32).toNat ≠ y.toNat := fun he => hne (BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, he]; exact Nat.mod_eq_of_lt hy))
  omega

end CortexM.Prove
