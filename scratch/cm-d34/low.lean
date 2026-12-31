import CortexM.Prove
/- A word below 64 whose low byte is below 32: its low 5 bits are its low byte. Generic statements, for the linear solver. -/
set_option profiler true
theorem plain (n m : BitVec 32) (h1 : m.toNat ≤ 64) (h2 : n.toNat ≤ m.toNat) (h3 : (BitVec.setWidth 8 n).toNat ≤ 31) :
    (BitVec.setWidth 8 (BitVec.setWidth 5 n)).toNat = (BitVec.setWidth 8 n).toNat := by omega
theorem byMod (n m : BitVec 32) (h1 : m.toNat ≤ 64) (h2 : n.toNat ≤ m.toNat) (h3 : (BitVec.setWidth 8 n).toNat ≤ 31) :
    (BitVec.setWidth 8 (BitVec.setWidth 5 n)).toNat = (BitVec.setWidth 8 n).toNat := by
  simp only [BitVec.toNat_setWidth, Nat.reducePow] at *; omega
theorem noise1 (n m : BitVec 32) (h1 : m.toNat ≤ 64) (h2 : n.toNat ≤ m.toNat) (h3 : (BitVec.setWidth 8 n).toNat ≤ 31)
    (c : BitVec.setWidth 32 (BitVec.setWidth 5 n) - BitVec.setWidth 32 (BitVec.setWidth 5 n) + 1#32 = 1#32) :
    (BitVec.setWidth 8 (BitVec.setWidth 5 n)).toNat = (BitVec.setWidth 8 n).toNat := by omega
theorem noise2 (n m : BitVec 32) (h1 : m.toNat ≤ 64) (h2 : n.toNat ≤ m.toNat) (h3 : (BitVec.setWidth 8 n).toNat ≤ 31) (h0 : 1 ≤ n.toNat)
    (c : n - (n + 4294967295#32) = 1#32) :
    (BitVec.setWidth 8 (BitVec.setWidth 5 n)).toNat = (BitVec.setWidth 8 n).toNat := by omega
theorem noise3 (n m : BitVec 32) (h1 : m.toNat ≤ 64) (h2 : n.toNat ≤ m.toNat) (h3 : (BitVec.setWidth 8 n).toNat ≤ 31) (h0 : 1 ≤ n.toNat)
    (a : n - (n + 4294967295#32) = 1#32)
    (b : BitVec.setWidth 32 (BitVec.setWidth 8 n) - (BitVec.setWidth 32 (BitVec.setWidth 8 n) + 4294967295#32) = 1#32)
    (c : BitVec.setWidth 32 (BitVec.setWidth 5 n) - BitVec.setWidth 32 (BitVec.setWidth 5 n) + 1#32 = 1#32) :
    (BitVec.setWidth 8 (BitVec.setWidth 5 n)).toNat = (BitVec.setWidth 8 n).toNat := by omega
