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
    Gives (n / d) (n % d) (0x74#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, f⟩) := by sorry
end

/-! ### The search for the shift -/

/-- `a` is `n` shifted right by `sh`; the divisor fits into it, but not `2 ^ k` times. -/
def At (n d sh : Nat) (a : Word) (k : Nat) : Prop := a.toNat = n / 2 ^ sh ∧ d ≤ a.toNat ∧ a.toNat < d * 2 ^ k
run_cmd Lean.logInfo s!"CLOCK 2 {← IO.monoMsNow}"
theorem shr_toNat (a : Word) (w : Nat) : (a >>> w).toNat = a.toNat / 2 ^ w := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
run_cmd Lean.logInfo s!"CLOCK 3 {← IO.monoMsNow}"
theorem At.yes {n d sh : Nat} {a : Word} (w : Nat) (h : At n d sh a (w + w)) (c : d ≤ (a >>> w).toNat) : At n d (sh + w) (a >>> w) w := by
  refine ⟨?_, c, ?_⟩
  · rw [shr_toNat, h.1, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  · rw [shr_toNat, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), Nat.mul_assoc, ← Nat.pow_add]; exact h.2.2
run_cmd Lean.logInfo s!"CLOCK 4 {← IO.monoMsNow}"
theorem At.no {n d sh k : Nat} {a : Word} (w : Nat) (h : At n d sh a k) (c : ¬ d ≤ (a >>> w).toNat) : At n d sh a w := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [shr_toNat] at c
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).1 (Nat.lt_of_not_le c)

run_cmd Lean.logInfo s!"CLOCK 5 {← IO.monoMsNow}"
/-- The parts of the shift are added. -/
theorem sum1 {h1 h2 h3 h4 h5 D N r5 r6 : Word} {f : Flags} : ∃ f', srun udivCode 7 (0x5e#32, ⟨h4, D, N, h3, h5, r5, r6, h3, h2, h1, f⟩) =
    some (0x6c#32, ⟨h2 + h1 + h3 + h4, D, N, h2 + h1 + h3 + h4 + h5, h5, r5, h2 + h1, h3, h2, h1, f'⟩) := ⟨_, rfl⟩
run_cmd Lean.logInfo s!"CLOCK 6 {← IO.monoMsNow}"
/-- The divisor is shifted and subtracted. -/
theorem sum2 {r0 S D N r4 r6 s0 s1 s2 : Word} {f : Flags} : ∃ f', srun udivCode 4 (0x6c#32, ⟨r0, D, N, S, r4, 1#32, r6, s0, s1, s2, f⟩) =
    some (0x74#32, ⟨r0, D, N, S, D <<< (S.toNat % 256), 1#32 <<< (S.toNat % 256), N - D <<< (S.toNat % 256), s0, s1, s2, f'⟩) := ⟨_, rfl⟩

run_cmd Lean.logInfo s!"CLOCK 7 {← IO.monoMsNow}"
/-- The last comparison of the search, by 1. -/
theorem cmp1 {h1 h2 h3 h4 a D N r5 s0 : Word} {f : Flags} : srun udivCode 5 (0x50#32, ⟨h4, D, N, h3, a, r5, 0#32, s0, h2, h1, f⟩) =
    some (0x5a#32, ⟨h4, D, N, h3, 1#32, 1#32, 0#32, h3, h2, h1, subFlags D (a >>> 1) (D - a >>> 1)⟩) := rfl

section
variable {d n : Nat} {D N : Word} (hD : D.toNat = d) (hN : N.toNat = n) (hd : 0 < d)
include hD hN hd

run_cmd Lean.logInfo s!"CLOCK 8 {← IO.monoMsNow}"
theorem ls_t {a : Word} (h : d ≤ a.toNat) : Cond.ls.holds (subFlags D a (D - a)) = true := ls_iff.trans (decide_eq_true (hD ▸ h))
run_cmd Lean.logInfo s!"CLOCK 9 {← IO.monoMsNow}"
theorem ls_f {a : Word} (h : ¬ d ≤ a.toNat) : Cond.ls.holds (subFlags D a (D - a)) = false := ls_iff.trans (decide_eq_false (hD ▸ h))
run_cmd Lean.logInfo s!"CLOCK 10 {← IO.monoMsNow}"
theorem hi_f {a : Word} (h : d ≤ a.toNat) : Cond.hi.holds (subFlags D a (D - a)) = false := hi_iff.trans (congrArg (!·) (decide_eq_true (hD ▸ h)))
run_cmd Lean.logInfo s!"CLOCK 11 {← IO.monoMsNow}"
theorem hi_t {a : Word} (h : ¬ d ≤ a.toNat) : Cond.hi.holds (subFlags D a (D - a)) = true := hi_iff.trans (congrArg (!·) (decide_eq_false (hD ▸ h)))

run_cmd Lean.logInfo s!"CLOCK 12 {← IO.monoMsNow}"
theorem found {h1 h2 h3 h4 h5 r6 a : Word} {f : Flags} {s : Nat} (h32 : s < 32) (hs : (h2 + h1 + h3 + h4 + h5).toNat = s) (h : At n d s a 1) :
    Gives (n / d) (n % d) (0x5e#32, ⟨h4, D, N, h3, h5, 1#32, r6, h3, h2, h1, f⟩) := by
  obtain ⟨ha, hlo, hup⟩ := h
  have hp := Nat.two_pow_pos s
  rw [ha] at hlo hup
  have lo : d * 2 ^ s ≤ n := (Nat.le_div_iff_mul_le hp).1 hlo
  have up : n < 2 * (d * 2 ^ s) := by
    have := (Nat.div_lt_iff_lt_mul hp).1 hup
    rwa [Nat.pow_one, Nat.mul_comm d 2, Nat.mul_assoc] at this
  have hNl := N.isLt
  have h256 : (h2 + h1 + h3 + h4 + h5).toNat % 256 = s := by omega
  have hm : (D <<< ((h2 + h1 + h3 + h4 + h5).toNat % 256)).toNat = d * 2 ^ s := by
    rw [h256, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hD]; exact Nat.mod_eq_of_lt (by omega)
  have hx : (N - D <<< ((h2 + h1 + h3 + h4 + h5).toNat % 256)).toNat = n - d * 2 ^ s := by rw [BitVec.toNat_sub, hN, hm]; omega
  have hone : (1#32 <<< ((h2 + h1 + h3 + h4 + h5).toNat % 256)).toNat = 2 ^ s := by rw [h256]; exact one_shl h32
  have e1 : n = d * 2 ^ s + (N - D <<< ((h2 + h1 + h3 + h4 + h5).toNat % 256)).toNat := by rw [hx]; omega
  have e2 : (N - D <<< ((h2 + h1 + h3 + h4 + h5).toNat % 256)).toNat < d * 2 ^ s := by rw [hx]; omega
  obtain ⟨_, b1⟩ := sum1 (h1 := h1) (h2 := h2) (h3 := h3) (h4 := h4) (h5 := h5) (D := D) (N := N) (r5 := 1#32) (r6 := r6) (f := f)
  refine .go 7 b1 ?_
  obtain ⟨_, b2⟩ := sum2 (r0 := h2 + h1 + h3 + h4) (S := h2 + h1 + h3 + h4 + h5) (D := D) (N := N) (r4 := h5) (r6 := h2 + h1) (s0 := h3) (s1 := h2) (s2 := h1)
  refine .go 4 b2 ?_
  exact after (S := h2 + h1 + h3 + h4 + h5) (m := D <<< ((h2 + h1 + h3 + h4 + h5).toNat % 256)) (one := 1#32 <<< ((h2 + h1 + h3 + h4 + h5).toNat % 256))
    (x := N - D <<< ((h2 + h1 + h3 + h4 + h5).toNat % 256)) hD hd h32 hs hone hm e1 e2

run_cmd Lean.logInfo s!"CLOCK 13 {← IO.monoMsNow}"
theorem fifth {h1 h2 h3 h4 a r5 s0 : Word} {f : Flags} {s : Nat} (h32 : s < 31) (hs : (h2 + h1 + h3 + h4).toNat = s) (h : At n d s a 2) :
    Gives (n / d) (n % d) (0x50#32, ⟨h4, D, N, h3, a, r5, 0#32, s0, h2, h1, f⟩) := by
  have e1 : (h2 + h1 + h3 + h4 + 1#32).toNat = s + 1 := by rw [BitVec.toNat_add, hs]; simp only [BitVec.toNat_ofNat]; omega
  have e0 : (h2 + h1 + h3 + h4 + 0#32).toNat = s := by rw [BitVec.add_zero]; exact hs
  refine .go 5 cmp1 ?_
  by_cases c : d ≤ (a >>> 1).toNat
  · refine .br true rfl rfl (ls_t hD hN hd c) ?_
    exact found (h1 := h1) (h2 := h2) (h3 := h3) (h4 := h4) (h5 := 1#32) (a := a >>> 1) (s := s + 1) hD hN hd (by omega) e1 (h.yes 1 c)
  · refine .br false rfl rfl (ls_f hD hN hd c) ?_
    refine .go 1 rfl ?_
    exact found (h1 := h1) (h2 := h2) (h3 := h3) (h4 := h4) (h5 := 0#32) (a := a) (s := s) hD hN hd (by omega) e0 (h.no 1 c)

run_cmd Lean.logInfo s!"CLOCK 14 {← IO.monoMsNow}"
theorem fourth {h1 h2 h3 a r0 r5 s0 : Word} {f : Flags} {s : Nat} (h32 : s < 29) (hs : (h2 + h1 + h3).toNat = s) (h : At n d s a 4) {k : Word}
    (hk : k = 0x42#32 ∨ k = 0xa4#32) : Gives (n / d) (n % d) (k, ⟨r0, D, N, h3, a, r5, 0#32, s0, h2, h1, f⟩) := by
  have yes := fun (c : d ≤ (a >>> 2).toNat) r5 s0 f => fifth hD hN hd (h1 := h1) (h2 := h2) (h3 := h3) (h4 := 2#32) (r5 := r5) (s0 := s0) (f := f)
    (by omega) (by rw [BitVec.toNat_add, hs]; simp only [BitVec.toNat_ofNat]; omega) (h.yes 2 c)
  have no := fun (c : ¬ d ≤ (a >>> 2).toNat) r5 s0 f => fifth hD hN hd (h1 := h1) (h2 := h2) (h3 := h3) (h4 := 0#32) (r5 := r5) (s0 := s0) (f := f)
    (by omega) (by rw [BitVec.toNat_add, hs]; simp only [BitVec.toNat_ofNat]; omega) (h.no 2 c)
  rcases hk with rfl | rfl
  · refine .go 3 rfl ?_
    by_cases c : d ≤ (a >>> 2).toNat
    · refine .br true rfl rfl (ls_t hD hN hd c) ?_
      refine .go 2 rfl ?_
      refine .br true rfl rfl (ls_t hD hN hd c) ?_
      refine .go 1 rfl ?_
      exact yes c _ _ _
    · refine .br false rfl rfl (ls_f hD hN hd c) ?_
      refine .go 1 rfl ?_
      refine .br true rfl rfl (hi_t hD hN hd c) ?_
      exact no c _ _ _
  · refine .go 3 rfl ?_
    by_cases c : d ≤ (a >>> 2).toNat
    · refine .br false rfl rfl (hi_f hD hN hd c) ?_
      refine .go 2 rfl ?_
      refine .br true rfl rfl (ls_t hD hN hd c) ?_
      refine .go 1 rfl ?_
      exact yes c _ _ _
    · refine .br true rfl rfl (hi_t hD hN hd c) ?_
      refine .go 1 rfl ?_
      refine .br true rfl rfl (hi_t hD hN hd c) ?_
      exact no c _ _ _

run_cmd Lean.logInfo s!"CLOCK 15 {← IO.monoMsNow}"
theorem third {h1 h2 a r0 r5 s0 s1 : Word} {f : Flags} {s : Nat} (h32 : s < 25) (hs : (h2 + h1).toNat = s) (h : At n d s a 8) :
    Gives (n / d) (n % d) (0x34#32, ⟨r0, D, N, h2, a, r5, 0#32, s0, s1, h1, f⟩) := by
  refine .go 4 rfl ?_
  by_cases c : d ≤ (a >>> 4).toNat
  · refine .br true rfl rfl (ls_t hD hN hd c) ?_
    refine .go 2 rfl ?_
    refine .br false rfl rfl (hi_f hD hN hd c) ?_
    refine .go 1 rfl ?_
    exact fourth hD hN hd (h1 := h1) (h2 := h2) (h3 := 4#32) (by omega) (by rw [BitVec.toNat_add, hs]; simp only [BitVec.toNat_ofNat]; omega) (h.yes 4 c) (.inr rfl)
  · refine .br false rfl rfl (ls_f hD hN hd c) ?_
    refine .go 1 rfl ?_
    refine .br false rfl rfl (ls_f hD hN hd c) ?_
    exact fourth hD hN hd (h1 := h1) (h2 := h2) (h3 := 0#32) (s := s) (by omega) (by rw [BitVec.toNat_add, hs]; simp only [BitVec.toNat_ofNat]; omega) (h.no 4 c) (.inl rfl)

run_cmd Lean.logInfo s!"CLOCK 16 {← IO.monoMsNow}"
theorem second {h1 a r0 r3 r5 s0 s1 : Word} {f : Flags} {s : Nat} (h32 : s < 17) (hs : h1.toNat = s) (h : At n d s a 16) {k : Word}
    (hk : k = 0x26#32 ∨ k = 0x8c#32) : Gives (n / d) (n % d) (k, ⟨r0, D, N, r3, a, r5, 0#32, s0, s1, h1, f⟩) := by
  have yes := fun (c : d ≤ (a >>> 8).toNat) r0 r5 s0 s1 f => third hD hN hd (h1 := h1) (h2 := 8#32) (r0 := r0) (r5 := r5) (s0 := s0) (s1 := s1) (f := f)
    (by omega) (by rw [BitVec.toNat_add, hs]; simp only [BitVec.toNat_ofNat]; omega) (h.yes 8 c)
  have no := fun (c : ¬ d ≤ (a >>> 8).toNat) r0 r5 s0 s1 f => third hD hN hd (h1 := h1) (h2 := 0#32) (r0 := r0) (r5 := r5) (s0 := s0) (s1 := s1) (f := f)
    (by omega) (by rw [BitVec.toNat_add, hs]; simp only [BitVec.toNat_ofNat]; omega) (h.no 8 c)
  rcases hk with rfl | rfl
  · refine .go 3 rfl ?_
    by_cases c : d ≤ (a >>> 8).toNat
    · refine .br true rfl rfl (ls_t hD hN hd c) ?_
      refine .go 2 rfl ?_
      refine .br true rfl rfl (ls_t hD hN hd c) ?_
      refine .go 1 rfl ?_
      exact yes c _ _ _ _ _
    · refine .br false rfl rfl (ls_f hD hN hd c) ?_
      refine .go 1 rfl ?_
      refine .br true rfl rfl (hi_t hD hN hd c) ?_
      exact no c _ _ _ _ _
  · refine .go 3 rfl ?_
    by_cases c : d ≤ (a >>> 8).toNat
    · refine .br false rfl rfl (hi_f hD hN hd c) ?_
      refine .go 2 rfl ?_
      refine .br true rfl rfl (ls_t hD hN hd c) ?_
      refine .go 1 rfl ?_
      exact yes c _ _ _ _ _
    · refine .br true rfl rfl (hi_t hD hN hd c) ?_
      refine .go 1 rfl ?_
      refine .br true rfl rfl (hi_t hD hN hd c) ?_
      exact no c _ _ _ _ _

run_cmd Lean.logInfo s!"CLOCK 17 {← IO.monoMsNow}"
/-- The routine, after its prologue. -/
theorem divides {r2 r3 r4 r5 r6 s0 s1 s2 : Word} {f : Flags} :
    Gives (n / d) (n % d) (0x6#32, ⟨N, D, r2, r3, r4, r5, r6, s0, s1, s2, f⟩) := by
  refine .go 2 rfl ?_
  by_cases c : d ≤ n
  · refine .br true rfl rfl (cs_iff.trans (decide_eq_true (by rw [hD, hN]; exact c))) ?_
    have h : At n d 0 N (16 + 16) := ⟨by rw [hN, Nat.pow_zero, Nat.div_one], by rw [hN]; exact c, by have := N.isLt; omega⟩
    refine .go 5 rfl ?_
    by_cases c' : d ≤ (N >>> 16).toNat
    · refine .br true rfl rfl (ls_t hD hN hd c') ?_
      refine .go 3 rfl ?_
      refine .br false rfl rfl (hi_f hD hN hd c') ?_
      refine .go 1 rfl ?_
      exact second hD hN hd (h1 := 16#32) (by omega) (by decide) (h.yes 16 c') (.inr rfl)
    · refine .br false rfl rfl (ls_f hD hN hd c') ?_
      refine .go 2 rfl ?_
      refine .br false rfl rfl (ls_f hD hN hd c') ?_
      exact second hD hN hd (h1 := 0#32) (s := 0) (by omega) (by decide) (h.no 16 c') (.inl rfl)
  · refine .br false rfl rfl (cs_iff.trans (decide_eq_false (by rw [hD, hN]; exact c))) ?_
    refine .go 2 rfl ⟨_, _, .inl rfl, .refl, ?_, ?_⟩
    · show (0#32).toNat = _
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    · show N.toNat = _
      rw [hN, Nat.mod_eq_of_lt (by omega)]
end

end CortexM.Prove
