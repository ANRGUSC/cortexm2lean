import CortexM.Prove.SoftDivA
namespace CortexM.Prove
open CortexM.Machine
section
variable {d n s : Nat} {D N : Word} (hD : D.toNat = d) (hd : 0 < d)
include hD hd
set_option maxHeartbeats 400000 in
/-- After the first subtraction. -/
theorem after {R0 S m one x s0 s1 s2 : Word} {f : Flags} (h32 : s < 32) (hS : S.toNat = s) (hone : one.toNat = 2 ^ s) (hm : m.toNat = d * 2 ^ s)
    (hn : n = d * 2 ^ s + x.toNat) (up : x.toNat < d * 2 ^ s) :
    Gives (n / d) (n % d) (0x74#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, f⟩) := by
  refine .go 1 rfl ?_
  by_cases c : d ≤ x.toNat
  · refine .br true rfl rfl (cs_iff.trans (decide_eq_true (by rw [hD]; exact c))) ?_
    refine .go 1 rfl ?_
    by_cases big : m.toNat < 2 ^ 31
    · refine .br false rfl rfl (mi_zero.trans (msb_small big)) ?_
      refine .go 3 rfl ?_
      refine .br true rfl rfl rfl ?_
      exact steps (A := 1) hd hS h32 hone hm big (by omega) (by rw [hone, Nat.mul_one]) (by rw [hone]; exact hn)
    · refine .br true rfl rfl (mi_zero.trans (msb_large (by omega))) ?_
      have hNl := m.isLt; have hxl := x.isLt
      have hs : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with h | h
        · subst h; simp only [Nat.pow_zero, Nat.mul_one] at *; omega
        · exact h
      have e2 : 2 ^ s = 2 ^ (s - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
      have hS' : (S - 1#32).toNat = s - 1 := by rw [BitVec.toNat_sub, hS]; simp only [BitVec.toNat_ofNat]; omega
      have hk : (31#32 &&& (S - 1#32)).toNat % 256 = s - 1 := by
        rw [BitVec.and_comm, mask_toNat hS' (by omega)]; omega
      have hone' : (1#32 <<< ((31#32 &&& (S - 1#32)).toNat % 256)).toNat = 2 ^ (s - 1) := by rw [hk]; exact one_shl (by omega)
      have hm2 : m.toNat = 2 * (d * 2 ^ (s - 1)) := by rw [hm, e2, ← Nat.mul_assoc, Nat.mul_comm]
      have hm' : (m >>> 1).toNat = d * 2 ^ (s - 1) := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hm2]; omega
      obtain ⟨_, b1⟩ := half1 (R0 := R0) (D := D) (N := N) (S := S) (m := m) (one := one) (x := x) (s0 := s0) (s1 := s1) (s2 := s2)
        (f := subFlags m 0#32 (m - 0#32))
      refine .go 7 b1 ?_
      obtain ⟨_, b2⟩ := half2 (one' := 1#32 <<< ((31#32 &&& (S - 1#32)).toNat % 256)) (D := D) (y := 31#32 &&& (S - 1#32)) (S' := S - 1#32) (m' := m >>> 1)
        (one := one) (x := x) (s1 := s1) (s2 := s2)
      refine .go 5 b2 ?_
      refine .go 2 half3 ?_
      by_cases g : (m >>> 1).toNat ≤ x.toNat
      · have hx1 : (x - m >>> 1).toNat = x.toNat - (m >>> 1).toNat := by rw [BitVec.toNat_sub]; omega
        have hmsb : (x - m >>> 1).msb = false := msb_small (by omega)
        refine .br true rfl rfl (ge_zero.trans (congrArg (!·) hmsb)) ?_
        refine half hD hd (b := 1) hs h32 hS' hone' hone hm' (by omega) (by omega) ?_ ?_ ?_
        · show ((1#32 <<< ((31#32 &&& (S - 1#32)).toNat % 256)) &&& ~~~((x - m >>> 1).sshiftRight 31)).toNat = _
          rw [asr_pos hmsb, show ~~~(0#32) = BitVec.allOnes 32 by decide, BitVec.and_allOnes, hone', Nat.mul_one]
        · show (x - m >>> 1).toNat < _
          omega
        · show n = _ + (x - m >>> 1).toNat
          rw [hx1, Nat.mul_one, Nat.mul_add, ← hm']; omega
      · have hmsb : (x - m >>> 1).msb = true := msb_large (by rw [BitVec.toNat_sub]; omega)
        refine .br false rfl rfl (ge_zero.trans (congrArg (!·) hmsb)) ?_
        refine .go 1 rfl ?_
        refine half hD hd (b := 0) hs h32 hS' hone' hone hm' (by omega) (by omega) ?_ (by omega) ?_
        · show ((1#32 <<< ((31#32 &&& (S - 1#32)).toNat % 256)) &&& ~~~((x - m >>> 1).sshiftRight 31)).toNat = _
          rw [asr_neg hmsb, show ~~~(4294967295#32) = 0#32 by decide, BitVec.and_zero]; rfl
        · rw [Nat.mul_zero, Nat.add_zero]; exact hn
  · refine .br false rfl rfl (cs_iff.trans (decide_eq_false (by rw [hD]; exact c))) ?_
    refine .go 3 rfl ⟨_, _, .inr (.inl rfl), .refl, ?_, ?_⟩
    · show one.toNat = _
      rw [hn, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), Nat.add_zero, hone]
    · show x.toNat = _
      rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
end
end CortexM.Prove
