import CortexM.Prove
open CortexM.Prove CortexM.Machine
def img : Image := { profile := .v6m, sha256 := "", entry := 0, code := [], data := [] }
set_option trace.cm.omega true
theorem t1 (b : Word) (x0 x1 x2 : BitVec 32) (E : Env) (hE : E.Ok img [(b, 8192)]) (hb : (BitVec.toNat b + 8192) % 8 = 0) (hbd : BitVec.toNat b + 8192 < 2 ^ 32)
  (r2' : x2.toNat < 4294967296) (r1' : x1.toNat < 4294967296) (h1 : 0 < x1.toNat) (r0' : x0.toNat < 4294967296)
  (a : x0.toNat % x1.toNat < x1.toNat ∧ x0.toNat / x1.toNat ≤ x0.toNat ∧ (x0.toNat % x1.toNat = 0 ∨ 2 * (x0.toNat / x1.toNat) + 1 ≤ x0.toNat)) (h : x0 % x1 ≤ x2) : x0.toNat % x1.toNat ≤ x2.toNat := by cm_solve
theorem t2 (b : Word) (x0 x1 x2 : BitVec 32) (E : Env) (hE : E.Ok img [(b, 8192)]) (hb : (BitVec.toNat b + 8192) % 8 = 0) (hbd : BitVec.toNat b + 8192 < 2 ^ 32)
  (r2' : x2.toNat < 4294967296) (r1' : x1.toNat < 4294967296) (h1 : 0 < x1.toNat) (r0' : x0.toNat < 4294967296)
  (h : x0 % x1 ≤ x2) : x0.toNat % x1.toNat ≤ x2.toNat := by cm_solve
theorem t3 (b : Word) (x0 x1 x2 : BitVec 32) (E : Env) (hE : E.Ok img [(b, 8192)]) 
  (a : x0.toNat % x1.toNat < x1.toNat ∧ x0.toNat / x1.toNat ≤ x0.toNat ∧ (x0.toNat % x1.toNat = 0 ∨ 2 * (x0.toNat / x1.toNat) + 1 ≤ x0.toNat)) (h : x0 % x1 ≤ x2) :
  (x0 / x1).toNat = x0.toNat / x1.toNat + if x2.toNat < x0.toNat % x1.toNat then 1 else 0 := by cm_solve
