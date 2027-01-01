import CortexM.Prove.SoftDivA
namespace CortexM.Prove
open CortexM.Machine
set_option Elab.async false
section
variable {d n s : Nat} {D N : Word} (hD : D.toNat = d) (hd : 0 < d)
include hD hd
run_cmd Lean.logInfo s!"CLOCK 1 {← IO.monoMsNow}"
set_option maxHeartbeats 400000 in
/-- After the first subtraction. -/
theorem after {R0 S m one x s0 s1 s2 : Word} {f : Flags} (h32 : s < 32) (hS : S.toNat = s) (hone : one.toNat = 2 ^ s) (hm : m.toNat = d * 2 ^ s)
    (hn : n = d * 2 ^ s + x.toNat) (up : x.toNat < d * 2 ^ s) :
    Gives (n / d) (n % d) (0x74#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, f⟩) := by
  have xm : x.toNat < m.toNat := by rw [hm]; exact up
  have o1 : one.toNat = 2 ^ s * 1 := by rw [hone, Nat.mul_one]
  have n1 : n = d * one.toNat + x.toNat := by rw [hone]; exact hn
  refine .go 1 cmp2 ?_
  by_cases c : d ≤ x.toNat
  · refine .br true rfl rfl (cs_iff.trans (decide_eq_true (by rw [hD]; exact c))) ?_
    refine .go 1 cmp3 ?_
    by_cases big : m.toNat < 2 ^ 31
    · refine .br false rfl rfl (mi_zero.trans (msb_small big)) ?_
      refine .go 3 moves ?_
      refine .br true rfl rfl rfl ?_
      exact steps (A := 1) (R := one) (one := one) (x := x) (S := S) (m := m) hd hS h32 hone hm big xm o1 n1
    · refine .br true rfl rfl (mi_zero.trans (msb_large (Nat.le_of_not_lt big))) ?_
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
      have h31' : (m >>> 1).toNat < 2 ^ 31 := by rw [shr1]; omega
      have mm : m.toNat = 2 * (m >>> 1).toNat := by rw [hm2, hm']
      obtain ⟨_, b1⟩ := half1 (R0 := R0) (D := D) (N := N) (S := S) (m := m) (one := one) (x := x) (s0 := s0) (s1 := s1) (s2 := s2)
        (f := subFlags m 0#32 (m - 0#32))
      refine .go 7 b1 ?_
      obtain ⟨_, b2⟩ := half2 (one' := 1#32 <<< ((31#32 &&& (S - 1#32)).toNat % 256)) (D := D) (y := 31#32 &&& (S - 1#32)) (S' := S - 1#32) (m' := m >>> 1)
        (one := one) (x := x) (s1 := s1) (s2 := s2)
      refine .go 5 b2 ?_
      refine .go 2 half3 ?_
      by_cases g : (m >>> 1).toNat ≤ x.toNat
      · obtain ⟨hx1, hx2⟩ : (x - m >>> 1).toNat = x.toNat - (m >>> 1).toNat ∧ (x - m >>> 1).toNat < (m >>> 1).toNat := sub_fits mm xm g
        have hmsb : (x - m >>> 1).msb = false := msb_small (Nat.lt_trans hx2 h31')
        have z : ((1#32 <<< ((31#32 &&& (S - 1#32)).toNat % 256)) &&& ~~~((x - m >>> 1).sshiftRight 31)).toNat = 2 ^ (s - 1) * 1 := by
          rw [asr_pos hmsb, show ~~~(0#32) = BitVec.allOnes 32 by decide, BitVec.and_allOnes, hone', Nat.mul_one]
        have nn : n = d * (2 ^ s + 2 ^ (s - 1) * 1) + (x - m >>> 1).toNat := by
          rw [hx1, Nat.mul_one, Nat.mul_add, ← hm', hn, Nat.add_assoc, Nat.add_sub_cancel' g]
        refine .br true rfl rfl (ge_zero.trans (congrArg (!·) hmsb)) ?_
        exact half (Z := (1#32 <<< ((31#32 &&& (S - 1#32)).toNat % 256)) &&& ~~~((x - m >>> 1).sshiftRight 31)) (y := x - m >>> 1) (S' := S - 1#32)
          (one' := 1#32 <<< ((31#32 &&& (S - 1#32)).toNat % 256)) (m' := m >>> 1) (one := one) hD hd (b := 1) hs h32 hS' hone' hone hm' h31' (by decide) z hx2 nn
      · have g' : x.toNat < (m >>> 1).toNat := Nat.lt_of_not_le g
        have hmsb : (x - m >>> 1).msb = true := msb_large (sub_wraps g' h31')
        have z : ((1#32 <<< ((31#32 &&& (S - 1#32)).toNat % 256)) &&& ~~~((x - m >>> 1).sshiftRight 31)).toNat = 2 ^ (s - 1) * 0 := by
          rw [asr_neg hmsb, show ~~~(4294967295#32) = 0#32 by decide, BitVec.and_zero]; rfl
        have nn : n = d * (2 ^ s + 2 ^ (s - 1) * 0) + x.toNat := by rw [Nat.mul_zero, Nat.add_zero]; exact hn
        refine .br false rfl rfl (ge_zero.trans (congrArg (!·) hmsb)) ?_
        refine .go 1 rfl ?_
        exact half (Z := (1#32 <<< ((31#32 &&& (S - 1#32)).toNat % 256)) &&& ~~~((x - m >>> 1).sshiftRight 31)) (y := x) (S' := S - 1#32)
          (one' := 1#32 <<< ((31#32 &&& (S - 1#32)).toNat % 256)) (m' := m >>> 1) (one := one) hD hd (b := 0) hs h32 hS' hone' hone hm' h31' (by decide) z g' nn
  · refine .br false rfl rfl (cs_iff.trans (decide_eq_false (by rw [hD]; exact c))) ?_
    refine .go 3 rfl ⟨_, _, .inr (.inl rfl), .refl, ?_, ?_⟩
    · show one.toNat = _
      rw [hn, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), Nat.add_zero, hone]
    · show x.toNat = _
      rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
end
end CortexM.Prove
