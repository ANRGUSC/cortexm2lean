import CortexM.Prove
open CortexM.Prove CortexM.Machine
def img : Image := { profile := .v6m, sha256 := "", entry := 0, code := [], data := [] }
set_option trace.cm.omega true
theorem t1 (x0 x1 x2 q r : BitVec 32) (E : Env) (hE : E.Ok img []) (h1 : 0 < x1.toNat) 
  (a1 : q.toNat = x0.toNat / x1.toNat) (a2 : r.toNat = x0.toNat % x1.toNat) (a3 : (q * x1).toNat = x0.toNat - r.toNat) (a4 : x0.toNat % x1.toNat < x1.toNat ∧ x0.toNat / x1.toNat ≤ x0.toNat)
  (h : x0 - q * x1 ≤ x2) (h' : x2.toNat < x0.toNat % x1.toNat) : False := by cm_solve
theorem t2 (x0 x1 x2 q r : BitVec 32) (E : Env) (hE : E.Ok img []) (h1 : 0 < x1.toNat) 
  (a1 : q.toNat = x0.toNat / x1.toNat) (a2 : r.toNat = x0.toNat % x1.toNat) (a3 : (x0 - q * x1).toNat = r.toNat) (a4 : x0.toNat % x1.toNat < x1.toNat ∧ x0.toNat / x1.toNat ≤ x0.toNat)
  (h : x0 - q * x1 ≤ x2) (h' : x2.toNat < x0.toNat % x1.toNat) : False := by cm_solve
