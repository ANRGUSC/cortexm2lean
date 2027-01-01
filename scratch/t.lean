import CortexM.Prove
open CortexM.Prove
variable (x0 x1 x2 : BitVec 32)
example (h1 : 0 < x1.toNat) (h : x0.toNat % x1.toNat ≤ x2.toNat) : x0.toNat % x1.toNat ≤ x2.toNat := by omega
example (h1 : 0 < x1.toNat) (h3 : x0.toNat % x1.toNat < x1.toNat) (h : x0.toNat % x1.toNat ≤ x2.toNat) : x0.toNat % x1.toNat ≤ x2.toNat := by omega
example (a b c : Nat) (h : a % b ≤ c) : a % b ≤ c := by omega
example (a b c : Nat) (h : ¬ a % b ≤ c) : c < a % b := by omega
example (a b c : Nat) (h : a / b ≤ c) : a / b ≤ c := by omega
set_option trace.cm.omega true in
example (img : CortexM.Machine.Image) (E : Env) (hE : E.Ok img []) (h1 : 0 < x1.toNat) (h : x0 % x1 ≤ x2) : x0.toNat % x1.toNat ≤ x2.toNat := by cm_solve
