import CortexM.Prove
open CortexM.Prove
set_option trace.cm.omega true
example (x0 x1 x2 : BitVec 32) (img : CortexM.Machine.Image) (E : Env) (hE : E.Ok img []) (h1 : 0 < x1.toNat) (h : x0 % x1 ≤ x2) : x0.toNat % x1.toNat ≤ x2.toNat := by cm_solve
example (x0 x1 x2 : BitVec 32) (img : CortexM.Machine.Image) (E : Env) (hE : E.Ok img []) (h1 : 0 < x1.toNat) (b : x0.toNat < 4294967296) (b2 : x2.toNat < 4294967296)  (b3 : x1.toNat < 4294967296) (h : x0 % x1 ≤ x2) : x0.toNat % x1.toNat ≤ x2.toNat := by cm_solve
example (x0 x1 x2 : BitVec 32) (img : CortexM.Machine.Image) (E : Env) (hE : E.Ok img []) (h1 : 0 < x1.toNat)
  (a : x0.toNat % x1.toNat < x1.toNat ∧ x0.toNat / x1.toNat ≤ x0.toNat ∧ (x0.toNat % x1.toNat = 0 ∨ 2 * (x0.toNat / x1.toNat) + 1 ≤ x0.toNat)) (h : x0 % x1 ≤ x2) : x0.toNat % x1.toNat ≤ x2.toNat := by cm_solve
example (x0 x1 x2 : Nat) (h1 : 0 < x1)
  (a : x0 % x1 < x1 ∧ x0 / x1 ≤ x0 ∧ (x0 % x1 = 0 ∨ 2 * (x0 / x1) + 1 ≤ x0)) (h : x0 % x1 ≤ x2) : x0 % x1 ≤ x2 := by omega
