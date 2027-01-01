import CortexM.Prove.Routine
import CortexM.Prove.ShiftSub
import CortexM.Prove.Exec
/-!
Division of unsigned 32-bit numbers on a core without a divide instruction.

Compilers call a routine of their runtime library for it. `udivWords` is that routine as the Rust runtime (compiler_builtins) has it for
Thumb-1; programs in C that are linked with it use the same one. It finds the largest shift `s` with `d * 2 ^ s ≤ n`, subtracts once and does
`s` steps of `ShiftSub.lean`, up to four of them in one round of a loop. Its paths are as many as the quotients, so a function that calls it
can't be proved path by path. `WP.udiv32` says what it returns: `n / d` in r0 and `n % d` in r1.

The theorem is about the list of instructions, at any address, for any program and any arguments with `d ≠ 0`. Another library, or another
version of it, is another list and needs a theorem of its own; a routine that is not in the list is run as before.
-/
namespace CortexM.Prove
open CortexM.Machine
set_option Elab.async false

/-- The routine, one number for every two bytes. -/
def udivWords : List Nat := [
  0xb5f0, 0xaf03, 0xb083, 0x4602, 0x4288, 0xd203, 0x2000, 0x4611, 0xb003, 0xbdf0, 0x0c10, 0x2600, 0x2310, 0x4281, 0x4634, 0xd930,
  0x9402, 0x4614, 0xd931, 0x0a23, 0x2008, 0x4299, 0xd932, 0x4633, 0xd800, 0x4603, 0x9301, 0x0923, 0x2004, 0x4299, 0xd92e, 0x4633,
  0xd92f, 0x08a0, 0x2502, 0x4281, 0xd930, 0x4630, 0xd800, 0x4628, 0x9300, 0x0864, 0x2501, 0x42a1, 0x462c, 0xd900, 0x4634, 0x9e02,
  0x9b01, 0x199e, 0x9b00, 0x18f3, 0x1818, 0x1903, 0x409d, 0x460c, 0x409c, 0x1b16, 0x428e, 0xd21d, 0x4632, 0x4628, 0x4611, 0xb003,
  0xbdf0, 0x461c, 0x9402, 0x4614, 0xd8cd, 0x4604, 0x0a23, 0x2008, 0x4299, 0xd8cc, 0x461c, 0x4633, 0xd9cb, 0xe7cb, 0x461c, 0x4633,
  0xd8cf, 0x4603, 0x08a0, 0x2502, 0x4281, 0xd8ce, 0x4604, 0x4630, 0xd9cd, 0xe7cd, 0x2c00, 0xd403, 0x4629, 0x4628, 0x4632, 0xe014,
  0x1e5b, 0x221f, 0x9300, 0x401a, 0x2001, 0x4090, 0x0864, 0x1b32, 0x17d3, 0x9301, 0x9002, 0x9b01, 0x4398, 0x2a00, 0xda00, 0x4632,
  0x4328, 0x428a, 0x9902, 0x9b00, 0xd391, 0x1e49, 0x2b00, 0xd00b, 0x2603, 0x401e, 0xd00a, 0x0055, 0x1b2a, 0x1c52, 0xd400, 0x4615,
  0x2e01, 0xd106, 0x1e5a, 0xe013, 0x4615, 0xe013, 0x4615, 0x461a, 0xe00e, 0x006d, 0x1b2a, 0x1c52, 0xd400, 0x4615, 0x2e02, 0xd101,
  0x1e9a, 0xe005, 0x006d, 0x1b2a, 0x1c52, 0xd400, 0x4615, 0x1eda, 0x2b04, 0xd208, 0x221f, 0x4013, 0x462a, 0x40da, 0x4029, 0x4308,
  0x4611, 0xb003, 0xbdf0, 0x2601, 0x1b34, 0xe001, 0x1f12, 0xd0f1, 0x006d, 0x192e, 0xd509, 0x006d, 0x192e, 0xd50a, 0x006d, 0x192e,
  0xd50b, 0x006d, 0x192e, 0xd4f1, 0xe00b, 0x4635, 0x006d, 0x192e, 0xd4f4, 0x4635, 0x006d, 0x192e, 0xd4f3, 0x4635, 0x006d, 0x192e,
  0xd4e4, 0x4635, 0xe7e2]

open Lean Elab Term Meta in
/-- The instructions of a list of 16-bit encodings, decoded now. -/
elab "instrs% " x:ident : term => do
  let n ← realizeGlobalConstNoOverload x
  let ws ← unsafe evalConst (List Nat) n
  return toExpr (ws.map fun w => decode .v6m (BitVec.ofNat 16 w) 0)

def udivCode : List (Option Instr) := instrs% udivWords

/-! ### Conditions after a comparison -/

section
variable {a b : Word}
run_cmd Lean.logInfo s!"CLOCK 1 {← IO.monoMsNow}"
theorem eq_of_sub {a b : Word} (e : a - b = 0#32) : a = b := by
  have := congrArg (· + b) e; simpa [BitVec.sub_add_cancel] using this
run_cmd Lean.logInfo s!"CLOCK 2 {← IO.monoMsNow}"
theorem ls_iff : Cond.ls.holds (subFlags a b (a - b)) = decide (a.toNat ≤ b.toNat) := by
  simp only [Cond.holds, subFlags, BitVec.le_def]
  by_cases h : a = b
  · subst h; simp
  · have h1 : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    have h2 : (a - b == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro e
      exact h (eq_of_sub e)
    rw [h2, Bool.or_false, ← decide_not]
    exact decide_eq_decide.2 (by omega)
run_cmd Lean.logInfo s!"CLOCK 3 {← IO.monoMsNow}"
theorem hi_iff : Cond.hi.holds (subFlags a b (a - b)) = !decide (a.toNat ≤ b.toNat) := by
  rw [← ls_iff]; simp only [Cond.holds, Bool.not_or, Bool.not_not]
run_cmd Lean.logInfo s!"CLOCK 4 {← IO.monoMsNow}"
theorem cs_iff : Cond.cs.holds (subFlags a b (a - b)) = decide (b.toNat ≤ a.toNat) := rfl
run_cmd Lean.logInfo s!"CLOCK 5 {← IO.monoMsNow}"
theorem cc_iff : Cond.cc.holds (subFlags a b (a - b)) = !decide (b.toNat ≤ a.toNat) := rfl
run_cmd Lean.logInfo s!"CLOCK 6 {← IO.monoMsNow}"
theorem eq_iff : Cond.eq.holds (subFlags a b (a - b)) = decide (a = b) := by
  simp only [Cond.holds, subFlags]
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]; intro e
    exact h (eq_of_sub e)
run_cmd Lean.logInfo s!"CLOCK 7 {← IO.monoMsNow}"
theorem ne_iff : Cond.ne.holds (subFlags a b (a - b)) = !decide (a = b) := by rw [← eq_iff]; rfl
run_cmd Lean.logInfo s!"CLOCK 8 {← IO.monoMsNow}"
theorem msb_small {x : Word} (h : x.toNat < 2 ^ 31) : x.msb = false := by
  rw [BitVec.msb_eq_decide]; exact decide_eq_false (by simp only [Nat.reduceSub]; omega)
run_cmd Lean.logInfo s!"CLOCK 9 {← IO.monoMsNow}"
theorem msb_large {x : Word} (h : 2 ^ 31 ≤ x.toNat) : x.msb = true := by
  rw [BitVec.msb_eq_decide]; exact decide_eq_true (by simp only [Nat.reduceSub]; omega)
end

/-- The state at position `k` leads to a return with quotient `q` and remainder `r`. -/
def Gives (q r : Nat) (x : Word × Small) : Prop :=
  ∃ k s, (k = 0x10#32 ∨ k = 0x7e#32 ∨ k = 0x142#32) ∧ To udivCode x (k, s) ∧ s.r0.toNat = q ∧ s.r1.toNat = r

section
variable {q r : Nat}
run_cmd Lean.logInfo s!"CLOCK 10 {← IO.monoMsNow}"
theorem Gives.go {x y} (n : Nat) (h1 : srun udivCode n x = some y) (h : Gives q r y) : Gives q r x :=
  let ⟨k, s, a, b, c⟩ := h; ⟨k, s, a, .go n h1 b, c⟩
run_cmd Lean.logInfo s!"CLOCK 11 {← IO.monoMsNow}"
theorem Gives.br {c d k s} (b : Bool) (hi : udivCode[k.toNat / 2]? = some (some (.b c d))) (he : k.toNat % 2 = 0) (hc : c.holds s.f = b)
    (h : Gives q r (bif b then k + 4 + d else k + 2, s)) : Gives q r (k, s) :=
  let ⟨k', s', a, b', c'⟩ := h; ⟨k', s', a, .br b hi he hc b', c'⟩

/-! ### One step on words -/

run_cmd Lean.logInfo s!"CLOCK 12 {← IO.monoMsNow}"
theorem dbl_toNat {x : Word} (h : x.toNat < 2 ^ 31) : (x <<< 1).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
run_cmd Lean.logInfo s!"CLOCK 13 {← IO.monoMsNow}"
theorem step_yes {m x : Word} (hm : m.toNat < 2 ^ 31) (hx : x.toNat < m.toNat) (h : m.toNat ≤ 2 * x.toNat + 1) :
    (x <<< 1 + (1#32 - m)).toNat = sub1 m.toNat x.toNat ∧ (x <<< 1 + (1#32 - m)).msb = false := by
  have e : (x <<< 1 + (1#32 - m)).toNat = 2 * x.toNat + 1 - m.toNat := by
    rw [BitVec.toNat_add, dbl_toNat (by omega), BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  exact ⟨by rw [e, sub1, ite_eq_left h], msb_small (by omega)⟩
run_cmd Lean.logInfo s!"CLOCK 14 {← IO.monoMsNow}"
theorem step_no {m x : Word} (hm : m.toNat < 2 ^ 31) (hx : x.toNat < m.toNat) (h : ¬ m.toNat ≤ 2 * x.toNat + 1) :
    (x <<< 1).toNat = sub1 m.toNat x.toNat ∧ (x <<< 1 + (1#32 - m)).msb = true := by
  refine ⟨by rw [dbl_toNat (by omega), sub1, ite_eq_right h], msb_large ?_⟩
  rw [BitVec.toNat_add, dbl_toNat (by omega), BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
run_cmd Lean.logInfo s!"CLOCK 15 {← IO.monoMsNow}"
theorem step_sub (y m : Word) : y - m + 1#32 = y + (1#32 - m) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-m)]

/-! ### The loop with four steps -/

section
variable {a0 a1 a3 m : Word} (hm : m.toNat < 2 ^ 31)
/-- At `k` with the value in r5. -/
def Stay (q r : Nat) (a0 a1 a3 m c : Word) (k : Word) (v : Nat) : Prop :=
  ∀ (x r6 s0 s1 s2 : Word) (f : Flags), x.toNat = v → v < m.toNat → Gives q r (k, ⟨a0, a1, c, a3, 1#32 - m, x, r6, s0, s1, s2, f⟩)
/-- At `k` with the value in r6. -/
def Take (q r : Nat) (a0 a1 a3 m c : Word) (k : Word) (v : Nat) : Prop :=
  ∀ (r5 x s0 s1 s2 : Word) (f : Flags), x.toNat = v → v < m.toNat → Gives q r (k, ⟨a0, a1, c, a3, 1#32 - m, r5, x, s0, s1, s2, f⟩)

variable {c : Word} {v : Nat}
include hm
run_cmd Lean.logInfo s!"CLOCK 16 {← IO.monoMsNow}"
theorem stay4 (h : Stay q r a0 a1 a3 m c 0x14c#32 (sub1 m.toNat v)) : Stay q r a0 a1 a3 m c 0x162#32 v := by
  intro x r6 s0 s1 s2 f hx hv; subst hx
  refine .go 2 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    refine .br false rfl rfl h2 ?_
    refine .br true rfl rfl rfl ?_
    refine .go 2 rfl ?_
    exact h _ _ _ _ _ _ h1 (sub1_lt hv)
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    exact .br true rfl rfl h2 (h _ _ _ _ _ _ h1 (sub1_lt hv))
run_cmd Lean.logInfo s!"CLOCK 17 {← IO.monoMsNow}"
theorem take4 (h : Stay q r a0 a1 a3 m c 0x14c#32 (sub1 m.toNat v)) : Take q r a0 a1 a3 m c 0x17a#32 v := by
  intro r5 x s0 s1 s2 f hx hv; subst hx
  refine .go 3 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    refine .br false rfl rfl h2 ?_
    refine .go 2 rfl ?_
    exact h _ _ _ _ _ _ h1 (sub1_lt hv)
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    exact .br true rfl rfl h2 (h _ _ _ _ _ _ h1 (sub1_lt hv))
run_cmd Lean.logInfo s!"CLOCK 18 {← IO.monoMsNow}"
theorem stay3 (h : Stay q r a0 a1 a3 m c 0x162#32 (sub1 m.toNat v)) (h' : Take q r a0 a1 a3 m c 0x17a#32 (sub1 m.toNat v)) :
    Stay q r a0 a1 a3 m c 0x15c#32 v := by
  intro x r6 s0 s1 s2 f hx hv; subst hx
  refine .go 2 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    exact .br true rfl rfl (congrArg (!·) h2) (h' _ _ _ _ _ _ h1 (sub1_lt hv))
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    exact .br false rfl rfl (congrArg (!·) h2) (h _ _ _ _ _ _ h1 (sub1_lt hv))
run_cmd Lean.logInfo s!"CLOCK 19 {← IO.monoMsNow}"
theorem take3 (h : Stay q r a0 a1 a3 m c 0x162#32 (sub1 m.toNat v)) (h' : Take q r a0 a1 a3 m c 0x17a#32 (sub1 m.toNat v)) :
    Take q r a0 a1 a3 m c 0x172#32 v := by
  intro r5 x s0 s1 s2 f hx hv; subst hx
  refine .go 3 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    exact .br false rfl rfl h2 (h' _ _ _ _ _ _ h1 (sub1_lt hv))
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    exact .br true rfl rfl h2 (h _ _ _ _ _ _ h1 (sub1_lt hv))
run_cmd Lean.logInfo s!"CLOCK 20 {← IO.monoMsNow}"
theorem stay2 (h : Stay q r a0 a1 a3 m c 0x15c#32 (sub1 m.toNat v)) (h' : Take q r a0 a1 a3 m c 0x172#32 (sub1 m.toNat v)) :
    Stay q r a0 a1 a3 m c 0x156#32 v := by
  intro x r6 s0 s1 s2 f hx hv; subst hx
  refine .go 2 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    exact .br true rfl rfl (congrArg (!·) h2) (h' _ _ _ _ _ _ h1 (sub1_lt hv))
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    exact .br false rfl rfl (congrArg (!·) h2) (h _ _ _ _ _ _ h1 (sub1_lt hv))
run_cmd Lean.logInfo s!"CLOCK 21 {← IO.monoMsNow}"
theorem take2 (h : Stay q r a0 a1 a3 m c 0x15c#32 (sub1 m.toNat v)) (h' : Take q r a0 a1 a3 m c 0x172#32 (sub1 m.toNat v)) :
    Take q r a0 a1 a3 m c 0x16a#32 v := by
  intro r5 x s0 s1 s2 f hx hv; subst hx
  refine .go 3 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    exact .br false rfl rfl h2 (h' _ _ _ _ _ _ h1 (sub1_lt hv))
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    exact .br true rfl rfl h2 (h _ _ _ _ _ _ h1 (sub1_lt hv))
run_cmd Lean.logInfo s!"CLOCK 22 {← IO.monoMsNow}"
theorem stay1 (h : Stay q r a0 a1 a3 m c 0x156#32 (sub1 m.toNat v)) (h' : Take q r a0 a1 a3 m c 0x16a#32 (sub1 m.toNat v)) :
    Stay q r a0 a1 a3 m c 0x150#32 v := by
  intro x r6 s0 s1 s2 f hx hv; subst hx
  refine .go 2 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    exact .br true rfl rfl (congrArg (!·) h2) (h' _ _ _ _ _ _ h1 (sub1_lt hv))
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    exact .br false rfl rfl (congrArg (!·) h2) (h _ _ _ _ _ _ h1 (sub1_lt hv))
run_cmd Lean.logInfo s!"CLOCK 23 {← IO.monoMsNow}"
theorem round (h : Stay q r a0 a1 a3 m c 0x14c#32 (subs m.toNat 4 v)) : Stay q r a0 a1 a3 m c 0x150#32 v :=
  have s4 := stay4 hm h; have t4 := take4 hm h
  have s3 := stay3 hm s4 t4; have t3 := take3 hm s4 t4
  stay1 hm (stay2 hm s3 t3) (take2 hm s3 t3)

run_cmd Lean.logInfo s!"CLOCK 24 {← IO.monoMsNow}"
/-- All rounds, from the test of the counter on. -/
theorem rounds (n : Nat) (hc : c.toNat = 4 * (n + 1)) (h : ∀ c', Stay q r a0 a1 a3 m c' 0x134#32 (subs m.toNat (4 * (n + 1)) v)) :
    Stay q r a0 a1 a3 m c 0x150#32 v := by
  induction n generalizing c v with
  | zero =>
    refine round hm fun x r6 s0 s1 s2 f hx hv => .go 1 rfl (.br true rfl rfl ?_ (h _ x r6 s0 s1 s2 _ hx hv))
    refine eq_iff.trans (decide_eq_true (BitVec.eq_of_toNat_eq (by simpa using hc)))
  | succ n ih =>
    refine round hm fun x r6 s0 s1 s2 f hx hv => .go 1 rfl (.br false rfl rfl ?_ ?_)
    · refine eq_iff.trans (decide_eq_false fun e => ?_)
      have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    · refine ih (c := c - 4#32) (by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega) (fun c' => ?_) x r6 s0 s1 s2 _ hx hv
      rw [← subs_add, show 4 + 4 * (n + 1) = 4 * (n + 1 + 1) by omega]
      exact h c'
end

/-! ### The steps before the loop -/

run_cmd Lean.logInfo s!"CLOCK 25 {← IO.monoMsNow}"
theorem mask_toNat {S : Word} {s : Nat} (hs : S.toNat = s) (h : s < 32) : (S &&& 31#32).toNat = s := by
  rw [BitVec.toNat_and, hs]; exact (Nat.and_two_pow_sub_one_eq_mod s 5).trans (Nat.mod_eq_of_lt h)

run_cmd Lean.logInfo s!"CLOCK 26 {← IO.monoMsNow}"
/-- From the last block on: quotient bits below, remainder above. -/
theorem last {d n s A : Nat} {R one x S r2 r4 r6 s0 s1 s2 : Word} {f : Flags} {x0 : Nat} (hd : 0 < d) (hs : S.toNat = s) (h32 : s < 32)
    (h1 : one.toNat = 2 ^ s) (hx0 : x0 < d * 2 ^ s) (hx : x.toNat = subs (d * 2 ^ s) s x0) (hR : R.toNat = 2 ^ s * A)
    (hn : n = d * R.toNat + x0) : Gives (n / d) (n % d) (0x134#32, ⟨R, one - 1#32, r2, S, r4, x, r6, s0, s1, s2, f⟩) := by
  have hq : x0 / d < 2 ^ s := (Nat.div_lt_iff_lt_mul hd).2 (by rw [Nat.mul_comm]; exact hx0)
  rw [subs_eq d s x0 hd hx0] at hx
  have hp := Nat.two_pow_pos s
  have hm : (one - 1#32).toNat = 2 ^ s - 1 := by
    have := one.isLt
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine .go 7 rfl ⟨_, _, .inr (.inr rfl), .refl, ?_, ?_⟩
  · show (R ||| ((one - 1#32) &&& x)).toNat = _
    have e : ((one - 1#32) &&& x).toNat = x0 / d := by
      rw [BitVec.toNat_and, hm, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, hx, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
    rw [BitVec.toNat_or, e, hR, ← Nat.two_pow_add_eq_or_of_lt hq, hn, Nat.mul_add_div hd, hR]
  · show (x >>> ((S &&& 31#32).toNat % 256)).toNat = _
    rw [mask_toNat hs h32, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hx, Nat.mul_add_div hp,
      Nat.div_eq_of_lt hq, Nat.add_zero, hn, Nat.mul_add_mod]

section
variable {a0 a1 a3 m : Word} (hm : m.toNat < 2 ^ 31) {v : Nat} {r6 : Word}
include hm
run_cmd Lean.logInfo s!"CLOCK 27 {← IO.monoMsNow}"
/-- The first of up to three single steps; the value is in r2. -/
theorem single1 (h : ∀ (r2 x s0 s1 s2 : Word) (f : Flags), x.toNat = sub1 m.toNat v → Gives q r (0x100#32, ⟨a0, a1, r2, a3, m, x, r6, s0, s1, s2, f⟩))
    (x r5 s0 s1 s2 : Word) (f : Flags) (hx : x.toNat = v) (hv : v < m.toNat) : Gives q r (0xf6#32, ⟨a0, a1, x, a3, m, r5, r6, s0, s1, s2, f⟩) := by
  subst hx
  refine .go 3 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    rw [← step_sub] at h1 h2
    refine .br false rfl rfl h2 ?_
    refine .go 1 rfl ?_
    exact h _ _ _ _ _ _ h1
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    rw [← step_sub] at h2
    refine .br true rfl rfl h2 ?_
    exact h _ _ _ _ _ _ h1
run_cmd Lean.logInfo s!"CLOCK 28 {← IO.monoMsNow}"
theorem single2 (h : ∀ (r2 x s0 s1 s2 : Word) (f : Flags), x.toNat = sub1 m.toNat v → Gives q r (0x11c#32, ⟨a0, a1, r2, a3, m, x, r6, s0, s1, s2, f⟩))
    (r2 x s0 s1 s2 : Word) (f : Flags) (hx : x.toNat = v) (hv : v < m.toNat) : Gives q r (0x112#32, ⟨a0, a1, r2, a3, m, x, r6, s0, s1, s2, f⟩) := by
  subst hx
  refine .go 3 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    rw [← step_sub] at h1 h2
    refine .br false rfl rfl h2 ?_
    refine .go 1 rfl ?_
    exact h _ _ _ _ _ _ h1
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    rw [← step_sub] at h2
    refine .br true rfl rfl h2 ?_
    exact h _ _ _ _ _ _ h1
run_cmd Lean.logInfo s!"CLOCK 29 {← IO.monoMsNow}"
theorem single3 (h : ∀ (r2 x s0 s1 s2 : Word) (f : Flags), x.toNat = sub1 m.toNat v → Gives q r (0x12e#32, ⟨a0, a1, r2, a3, m, x, r6, s0, s1, s2, f⟩))
    (r2 x s0 s1 s2 : Word) (f : Flags) (hx : x.toNat = v) (hv : v < m.toNat) : Gives q r (0x124#32, ⟨a0, a1, r2, a3, m, x, r6, s0, s1, s2, f⟩) := by
  subst hx
  refine .go 3 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    rw [← step_sub] at h1 h2
    refine .br false rfl rfl h2 ?_
    refine .go 1 rfl ?_
    exact h _ _ _ _ _ _ h1
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    rw [← step_sub] at h2
    refine .br true rfl rfl h2 ?_
    exact h _ _ _ _ _ _ h1
end

run_cmd Lean.logInfo s!"CLOCK 30 {← IO.monoMsNow}"
theorem rest4 {s : Nat} (a : s % 4 ≠ 0) (b : s % 4 ≠ 1) (c : s % 4 ≠ 2) : s % 4 = 3 := by omega

run_cmd Lean.logInfo s!"CLOCK 31 {← IO.monoMsNow}"
set_option maxHeartbeats 800000 in
/-- `s` steps from the value `x`, which is below the shifted divisor `m`. -/
theorem steps {d n s A : Nat} {R one x S m r5 r6 s0 s1 s2 : Word} {f : Flags} (hd : 0 < d) (hs : S.toNat = s) (h32 : s < 32)
    (h1 : one.toNat = 2 ^ s) (hm : m.toNat = d * 2 ^ s) (h31 : m.toNat < 2 ^ 31) (hx : x.toNat < m.toNat) (hR : R.toNat = 2 ^ s * A)
    (hn : n = d * R.toNat + x.toNat) : Gives (n / d) (n % d) (0xea#32, ⟨R, one, x, S, m, r5, r6, s0, s1, s2, f⟩) := by
  have fin : ∀ (r2 r4 y r6 s0 s1 s2 : Word) (f : Flags), y.toNat = subs m.toNat s x.toNat →
      Gives (n / d) (n % d) (0x134#32, ⟨R, one - 1#32, r2, S, r4, y, r6, s0, s1, s2, f⟩) :=
    fun _ _ _ _ _ _ _ _ hy => last hd hs h32 h1 (by rw [← hm]; exact hx) (by rw [← hm]; exact hy) hR hn
  -- after the single steps
  have mid : ∀ (c y r6 s0 s1 s2 : Word) (f : Flags), c.toNat = s - s % 4 → y.toNat = subs m.toNat (s % 4) x.toNat →
      Gives (n / d) (n % d) (0x130#32, ⟨R, one - 1#32, c, S, m, y, r6, s0, s1, s2, f⟩) := by
    intro c y r6 s0 s1 s2 f hc hy
    have hyl : subs m.toNat (s % 4) x.toNat < m.toNat := subs_lt _ hx
    refine .go 1 rfl ?_
    by_cases h4 : 4 ≤ s
    · refine .br true rfl rfl (cs_iff.trans (decide_eq_true (by rw [hs]; exact h4))) ?_
      refine .go 3 rfl ?_
      refine rounds h31 (s / 4 - 1) (hc.trans (by omega)) (fun c' => ?_) y _ _ _ _ _ hy hyl
      intro z r6 s0 s1 s2 f hz _
      refine fin _ _ _ _ _ _ _ _ ?_
      rw [hz, ← subs_add, show s % 4 + 4 * (s / 4 - 1 + 1) = s by omega]
    · refine .br false rfl rfl (cs_iff.trans (decide_eq_false (by rw [hs]; exact h4))) ?_
      refine fin _ _ _ _ _ _ _ _ ?_
      rw [hy, Nat.mod_eq_of_lt (by omega)]
  have h3 : (3#32 &&& S).toNat = s % 4 := by
    rw [BitVec.toNat_and, hs, Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod s 2
  have sub : ∀ k, k ≤ s → (S - BitVec.ofNat 32 k).toNat = s - k := by
    intro k hk; rw [BitVec.toNat_sub, hs]; simp only [BitVec.toNat_ofNat]; omega
  have is3 : ∀ k, k < 4 → s % 4 = k → 3#32 &&& S = BitVec.ofNat 32 k := fun k hk e =>
    BitVec.eq_of_toNat_eq (h3.trans (by rw [BitVec.toNat_ofNat]; omega))
  have not3 : ∀ k, k < 4 → s % 4 ≠ k → 3#32 &&& S ≠ BitVec.ofNat 32 k := fun k hk e e' =>
    e (h3.symm.trans (by rw [e', BitVec.toNat_ofNat]; omega))
  refine .go 2 rfl ?_
  by_cases h0 : s = 0
  · subst h0
    refine .br true rfl rfl (eq_iff.trans (decide_eq_true (BitVec.eq_of_toNat_eq hs))) ?_
    refine .go 2 rfl ?_
    exact fin _ _ _ _ _ _ _ _ rfl
  refine .br false rfl rfl (eq_iff.trans (decide_eq_false fun e : S = 0#32 => h0 (by rw [← hs, e]; rfl))) ?_
  refine .go 2 rfl ?_
  by_cases c0 : s % 4 = 0
  · refine .br true rfl rfl (beq_iff_eq.2 (is3 0 (by decide) c0)) ?_
    refine .go 3 rfl ?_
    exact mid _ _ _ _ _ _ _ (hs.trans (by rw [c0]; rfl)) (by rw [c0]; rfl)
  refine .br false rfl rfl (beq_eq_false_iff_ne.2 (not3 0 (by decide) c0)) ?_
  refine single1 h31 ?_ _ _ _ _ _ _ rfl hx
  intro r2 y s0 s1 s2 f hy
  have hyl : sub1 m.toNat x.toNat < m.toNat := sub1_lt hx
  refine .go 1 rfl ?_
  by_cases c1 : s % 4 = 1
  · refine .br false rfl rfl (ne_iff.trans (congrArg (!·) (decide_eq_true (is3 1 (by decide) c1)))) ?_
    refine .go 2 rfl ?_
    exact mid _ _ _ _ _ _ _ ((sub 1 (c1 ▸ Nat.mod_le s 4)).trans (by rw [c1])) (by rw [c1]; exact hy)
  refine .br true rfl rfl (ne_iff.trans (congrArg (!·) (decide_eq_false (not3 1 (by decide) c1)))) ?_
  refine single2 h31 ?_ _ _ _ _ _ _ hy hyl
  intro r2 y s0 s1 s2 f hy
  have hyl' := sub1_lt hyl
  refine .go 1 rfl ?_
  by_cases c2 : s % 4 = 2
  · refine .br false rfl rfl (ne_iff.trans (congrArg (!·) (decide_eq_true (is3 2 (by decide) c2)))) ?_
    refine .go 2 rfl ?_
    exact mid _ _ _ _ _ _ _ ((sub 2 (c2 ▸ Nat.mod_le s 4)).trans (by rw [c2])) (by rw [c2]; exact hy)
  refine .br true rfl rfl (ne_iff.trans (congrArg (!·) (decide_eq_false (not3 2 (by decide) c2)))) ?_
  refine single3 h31 ?_ _ _ _ _ _ _ hy hyl'
  intro r2 y s0 s1 s2 f hy
  have c3 : s % 4 = 3 := rest4 c0 c1 c2
  refine .go 1 rfl ?_
  exact mid _ _ _ _ _ _ _ ((sub 3 (c3 ▸ Nat.mod_le s 4)).trans (by rw [c3])) (by rw [c3]; exact hy)

end


run_cmd Lean.logInfo s!"CLOCK 32 {← IO.monoMsNow}"
theorem ge_zero {a : Word} : Cond.ge.holds (subFlags a 0#32 (a - 0#32)) = !a.msb := by
  simp only [Cond.holds, subFlags, BitVec.sub_zero]; cases a.msb <;> simp

run_cmd Lean.logInfo s!"CLOCK 33 {← IO.monoMsNow}"
theorem one_shl {k : Nat} (hk : k < 32) : (1#32 <<< k).toNat = 2 ^ k := by
  have := Nat.pow_lt_pow_right (a := 2) (by omega) hk
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := 1) (by omega), Nat.one_mul, Nat.mod_eq_of_lt this]
run_cmd Lean.logInfo s!"CLOCK 34 {← IO.monoMsNow}"
theorem asr_pos {x : Word} (h : x.msb = false) : x.sshiftRight 31 = 0#32 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_msb_cond, h]
  have : x.toNat < 2 ^ 31 := by
    rw [BitVec.msb_eq_decide] at h; have := of_decide_eq_false h; simp only [Nat.reduceSub] at this; omega
  simp only [Bool.false_eq_true, ↓reduceIte, Int.shiftRight_eq_div_pow, BitVec.toInt_zero]; omega
run_cmd Lean.logInfo s!"CLOCK 35 {← IO.monoMsNow}"
theorem asr_neg {x : Word} (h : x.msb = true) : x.sshiftRight 31 = 4294967295#32 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_msb_cond, h]
  have : 2 ^ 31 ≤ x.toNat := by
    rw [BitVec.msb_eq_decide] at h; have := of_decide_eq_true h; simp only [Nat.reduceSub] at this; omega
  have hx := x.isLt
  simp only [↓reduceIte, Int.shiftRight_eq_div_pow]
  rw [show (4294967295#32).toInt = -1 by decide]; omega

run_cmd Lean.logInfo s!"CLOCK 36 {← IO.monoMsNow}"
theorem shr1 {m : Word} : (m >>> 1).toNat = m.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
run_cmd Lean.logInfo s!"CLOCK 37 {← IO.monoMsNow}"
theorem sub_fits {x m h : Word} (hm : m.toNat = 2 * h.toNat) (hx : x.toNat < m.toNat) (g : h.toNat ≤ x.toNat) :
    (x - h).toNat = x.toNat - h.toNat ∧ (x - h).toNat < h.toNat := by
  have := x.isLt; have := h.isLt
  have e : (x - h).toNat = x.toNat - h.toNat := by rw [BitVec.toNat_sub]; omega
  exact ⟨e, by omega⟩
run_cmd Lean.logInfo s!"CLOCK 38 {← IO.monoMsNow}"
theorem sub_wraps {x h : Word} (g : x.toNat < h.toNat) (h31 : h.toNat < 2 ^ 31) : 2 ^ 31 ≤ (x - h).toNat := by
  rw [BitVec.toNat_sub]; omega
run_cmd Lean.logInfo s!"CLOCK 39 {← IO.monoMsNow}"
theorem mi_zero {a : Word} : Cond.mi.holds (subFlags a 0#32 (a - 0#32)) = a.msb := by
  simp only [Cond.holds, subFlags, BitVec.sub_zero]

run_cmd Lean.logInfo s!"CLOCK 40 {← IO.monoMsNow}"
/-- The half step with a shifted divisor above 2^31, in three pieces. -/
theorem half1 {R0 D N S m one x s0 s1 s2 : Word} {f : Flags} : ∃ f', srun udivCode 7 (0xc0#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, f⟩) =
    some (0xce#32, ⟨1#32 <<< ((31#32 &&& (S - 1#32)).toNat % 256), D, 31#32 &&& (S - 1#32), S - 1#32, m >>> 1, one, x, S - 1#32, s1, s2, f'⟩) := ⟨_, rfl⟩
run_cmd Lean.logInfo s!"CLOCK 41 {← IO.monoMsNow}"
theorem half2 {one' D y S' m' one x s1 s2 : Word} {f : Flags} : ∃ f', srun udivCode 5 (0xce#32, ⟨one', D, y, S', m', one, x, S', s1, s2, f⟩) =
    some (0xd8#32, ⟨one', D, x - m', (x - m').sshiftRight 31, m', one, x, S', (x - m').sshiftRight 31, one', f'⟩) := ⟨_, rfl⟩
run_cmd Lean.logInfo s!"CLOCK 42 {← IO.monoMsNow}"
theorem half3 {one' D y a3 S' m' one x : Word} {f : Flags} : srun udivCode 2 (0xd8#32, ⟨one', D, y, a3, m', one, x, S', a3, one', f⟩) =
    some (0xdc#32, ⟨one' &&& ~~~a3, D, y, a3, m', one, x, S', a3, one', subFlags y 0#32 (y - 0#32)⟩) := rfl

run_cmd Lean.logInfo s!"CLOCK 43 {← IO.monoMsNow}"
theorem cmp2 {R0 D N S m one x s0 s1 s2 : Word} {f : Flags} : srun udivCode 1 (0x74#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, f⟩) =
    some (0x76#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, subFlags x D (x - D)⟩) := rfl
run_cmd Lean.logInfo s!"CLOCK 44 {← IO.monoMsNow}"
theorem cmp3 {R0 D N S m one x s0 s1 s2 : Word} {f : Flags} : srun udivCode 1 (0xb4#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, f⟩) =
    some (0xb6#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, subFlags m 0#32 (m - 0#32)⟩) := rfl
run_cmd Lean.logInfo s!"CLOCK 45 {← IO.monoMsNow}"
theorem moves {R0 D N S m one x s0 s1 s2 : Word} {f : Flags} : srun udivCode 3 (0xb8#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, f⟩) =
    some (0xbe#32, ⟨one, one, x, S, m, one, x, s0, s1, s2, f⟩) := rfl

section
variable {d n s : Nat} {D N : Word} (hD : D.toNat = d) (hd : 0 < d)
include hD hd

run_cmd Lean.logInfo s!"CLOCK 46 {← IO.monoMsNow}"
set_option maxHeartbeats 1000000 in
/-- The shifted divisor was above 2^31: one step has been done with half of it. `Z` is the quotient bit of that step. -/
theorem half {S' one' m' one y Z a3 r6 s1 : Word} {f : Flags} {b : Nat} (hs : 1 ≤ s) (h32 : s < 32) (hS : S'.toNat = s - 1)
    (hone' : one'.toNat = 2 ^ (s - 1)) (hone : one.toNat = 2 ^ s) (hm : m'.toNat = d * 2 ^ (s - 1)) (h31 : m'.toNat < 2 ^ 31) (hb : b < 2)
    (hZ : Z.toNat = 2 ^ (s - 1) * b) (hy : y.toNat < m'.toNat) (hn : n = d * (2 ^ s + 2 ^ (s - 1) * b) + y.toNat) :
    Gives (n / d) (n % d) (0xe0#32, ⟨Z, D, y, a3, m', one, r6, S', s1, one', f⟩) := by
  have e2 : 2 ^ s = 2 ^ (s - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  have hR : (Z ||| one).toNat = 2 ^ (s - 1) * (2 + b) := by
    have : 2 ^ (s - 1) * b < 2 ^ s := by rw [e2]; exact Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos _)
    rw [BitVec.or_comm, BitVec.toNat_or, hZ, hone]
    have := Nat.two_pow_add_eq_or_of_lt this 1
    rw [Nat.mul_one] at this
    rw [← this, e2, Nat.mul_add]
  have hn' : n = d * (Z ||| one).toNat + y.toNat := by rw [hR, hn, e2, Nat.mul_add (2 ^ (s - 1))]
  refine .go 4 rfl ?_
  by_cases c : d ≤ y.toNat
  · refine .br false rfl rfl (cc_iff.trans (congrArg (!·) (decide_eq_true (by rw [hD]; exact c)))) ?_
    exact steps hd hS (by omega) hone' hm h31 hy hR hn'
  · refine .br true rfl rfl (cc_iff.trans (congrArg (!·) (decide_eq_false (by rw [hD]; exact c)))) ?_
    refine .go 1 rfl ⟨_, _, .inl rfl, .refl, ?_, ?_⟩
    · show (Z ||| one).toNat = _
      rw [hn', Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    · show y.toNat = _
      rw [hn', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

end
end CortexM.Prove
