import CortexM.Prove.Routine
import CortexM.Prove.ShiftSub
import CortexM.Prove.Exec
/-!
Division of unsigned 32-bit numbers on a core without a divide instruction.

Compilers call a routine of their runtime library for it. `udivWords` is that routine as the Rust runtime (compiler_builtins) has it for
Thumb-1; programs in C that are linked with it use the same one. It finds the largest shift `s` with `d * 2 ^ s ≤ n`, subtracts once and does
`s` steps of `ShiftSub.lean`, up to four of them in one round of a loop. Its paths are as many as the quotients, so a function that calls it
can't be proved path by path. `Udiv.call` says what it returns: `n / d` in r0 and `n % d` in r1.

The theorem is about the list of instructions, at any address, for any program and any arguments with `d ≠ 0`. Another library, or another
version of it, is another list and needs a theorem of its own; a routine that is not in the list is run as before.
-/
namespace CortexM.Prove.Udiv
open CortexM.Prove CortexM.Machine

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
theorem eq_of_sub {a b : Word} (e : a - b = 0#32) : a = b := by
  have := congrArg (· + b) e; simpa [BitVec.sub_add_cancel] using this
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
theorem hi_iff : Cond.hi.holds (subFlags a b (a - b)) = !decide (a.toNat ≤ b.toNat) := by
  rw [← ls_iff]; simp only [Cond.holds, Bool.not_or, Bool.not_not]
theorem cs_iff : Cond.cs.holds (subFlags a b (a - b)) = decide (b.toNat ≤ a.toNat) := rfl
theorem cc_iff : Cond.cc.holds (subFlags a b (a - b)) = !decide (b.toNat ≤ a.toNat) := rfl
theorem eq_iff : Cond.eq.holds (subFlags a b (a - b)) = decide (a = b) := by
  simp only [Cond.holds, subFlags]
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]; intro e
    exact h (eq_of_sub e)
theorem ne_iff : Cond.ne.holds (subFlags a b (a - b)) = !decide (a = b) := by rw [← eq_iff]; rfl
theorem msb_small {x : Word} (h : x.toNat < 2 ^ 31) : x.msb = false := by
  rw [BitVec.msb_eq_decide]; exact decide_eq_false (by simp only [Nat.reduceSub]; omega)
theorem msb_large {x : Word} (h : 2 ^ 31 ≤ x.toNat) : x.msb = true := by
  rw [BitVec.msb_eq_decide]; exact decide_eq_true (by simp only [Nat.reduceSub]; omega)
end

/-- The state at position `k` leads to a return with quotient `q` and remainder `r`. -/
def Gives (q r : Nat) (x : Word × Small) : Prop :=
  ∃ k s, (k = 0x10#32 ∨ k = 0x7e#32 ∨ k = 0x142#32) ∧ To udivCode x (k, s) ∧ s.r0.toNat = q ∧ s.r1.toNat = r

section
variable {q r : Nat}
theorem Gives.go {x y} (n : Nat) (h1 : srun udivCode n x = some y) (h : Gives q r y) : Gives q r x :=
  let ⟨k, s, a, b, c⟩ := h; ⟨k, s, a, .go n h1 b, c⟩
theorem Gives.br {c d k s} (b : Bool) (hi : udivCode[k.toNat / 2]? = some (some (.b c d))) (he : k.toNat % 2 = 0) (hc : c.holds s.f = b)
    (h : Gives q r (bif b then k + 4 + d else k + 2, s)) : Gives q r (k, s) :=
  let ⟨k', s', a, b', c'⟩ := h; ⟨k', s', a, .br b hi he hc b', c'⟩

/-! ### One step on words -/

theorem dbl_toNat {x : Word} (h : x.toNat < 2 ^ 31) : (x <<< 1).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
theorem step_yes {m x : Word} (hm : m.toNat < 2 ^ 31) (_hx : x.toNat < m.toNat) (h : m.toNat ≤ 2 * x.toNat + 1) :
    (x <<< 1 + (1#32 - m)).toNat = sub1 m.toNat x.toNat ∧ (x <<< 1 + (1#32 - m)).msb = false := by
  have e : (x <<< 1 + (1#32 - m)).toNat = 2 * x.toNat + 1 - m.toNat := by
    rw [BitVec.toNat_add, dbl_toNat (by omega), BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  exact ⟨by rw [e, sub1, ite_eq_left h], msb_small (by omega)⟩
theorem step_no {m x : Word} (hm : m.toNat < 2 ^ 31) (hx : x.toNat < m.toNat) (h : ¬ m.toNat ≤ 2 * x.toNat + 1) :
    (x <<< 1).toNat = sub1 m.toNat x.toNat ∧ (x <<< 1 + (1#32 - m)).msb = true := by
  refine ⟨by rw [dbl_toNat (by omega), sub1, ite_eq_right h], msb_large ?_⟩
  rw [BitVec.toNat_add, dbl_toNat (by omega), BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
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
theorem stay3 (h : Stay q r a0 a1 a3 m c 0x162#32 (sub1 m.toNat v)) (h' : Take q r a0 a1 a3 m c 0x17a#32 (sub1 m.toNat v)) :
    Stay q r a0 a1 a3 m c 0x15c#32 v := by
  intro x r6 s0 s1 s2 f hx hv; subst hx
  refine .go 2 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    exact .br true rfl rfl (congrArg (!·) h2) (h' _ _ _ _ _ _ h1 (sub1_lt hv))
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    exact .br false rfl rfl (congrArg (!·) h2) (h _ _ _ _ _ _ h1 (sub1_lt hv))
theorem take3 (h : Stay q r a0 a1 a3 m c 0x162#32 (sub1 m.toNat v)) (h' : Take q r a0 a1 a3 m c 0x17a#32 (sub1 m.toNat v)) :
    Take q r a0 a1 a3 m c 0x172#32 v := by
  intro r5 x s0 s1 s2 f hx hv; subst hx
  refine .go 3 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    exact .br false rfl rfl h2 (h' _ _ _ _ _ _ h1 (sub1_lt hv))
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    exact .br true rfl rfl h2 (h _ _ _ _ _ _ h1 (sub1_lt hv))
theorem stay2 (h : Stay q r a0 a1 a3 m c 0x15c#32 (sub1 m.toNat v)) (h' : Take q r a0 a1 a3 m c 0x172#32 (sub1 m.toNat v)) :
    Stay q r a0 a1 a3 m c 0x156#32 v := by
  intro x r6 s0 s1 s2 f hx hv; subst hx
  refine .go 2 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    exact .br true rfl rfl (congrArg (!·) h2) (h' _ _ _ _ _ _ h1 (sub1_lt hv))
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    exact .br false rfl rfl (congrArg (!·) h2) (h _ _ _ _ _ _ h1 (sub1_lt hv))
theorem take2 (h : Stay q r a0 a1 a3 m c 0x15c#32 (sub1 m.toNat v)) (h' : Take q r a0 a1 a3 m c 0x172#32 (sub1 m.toNat v)) :
    Take q r a0 a1 a3 m c 0x16a#32 v := by
  intro r5 x s0 s1 s2 f hx hv; subst hx
  refine .go 3 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    exact .br false rfl rfl h2 (h' _ _ _ _ _ _ h1 (sub1_lt hv))
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    exact .br true rfl rfl h2 (h _ _ _ _ _ _ h1 (sub1_lt hv))
theorem stay1 (h : Stay q r a0 a1 a3 m c 0x156#32 (sub1 m.toNat v)) (h' : Take q r a0 a1 a3 m c 0x16a#32 (sub1 m.toNat v)) :
    Stay q r a0 a1 a3 m c 0x150#32 v := by
  intro x r6 s0 s1 s2 f hx hv; subst hx
  refine .go 2 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    exact .br true rfl rfl (congrArg (!·) h2) (h' _ _ _ _ _ _ h1 (sub1_lt hv))
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    exact .br false rfl rfl (congrArg (!·) h2) (h _ _ _ _ _ _ h1 (sub1_lt hv))
theorem round (h : Stay q r a0 a1 a3 m c 0x14c#32 (subs m.toNat 4 v)) : Stay q r a0 a1 a3 m c 0x150#32 v :=
  have s4 := stay4 hm h; have t4 := take4 hm h
  have s3 := stay3 hm s4 t4; have t3 := take3 hm s4 t4
  stay1 hm (stay2 hm s3 t3) (take2 hm s3 t3)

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

theorem mask_toNat {S : Word} {s : Nat} (hs : S.toNat = s) (h : s < 32) : (S &&& 31#32).toNat = s := by
  rw [BitVec.toNat_and, hs]; exact (Nat.and_two_pow_sub_one_eq_mod s 5).trans (Nat.mod_eq_of_lt h)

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

theorem rest4 {s : Nat} (a : s % 4 ≠ 0) (b : s % 4 ≠ 1) (c : s % 4 ≠ 2) : s % 4 = 3 := by omega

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


theorem ge_zero {a : Word} : Cond.ge.holds (subFlags a 0#32 (a - 0#32)) = !a.msb := by
  simp only [Cond.holds, subFlags, BitVec.sub_zero]; cases a.msb <;> simp

theorem one_shl {k : Nat} (hk : k < 32) : (1#32 <<< k).toNat = 2 ^ k := by
  have := Nat.pow_lt_pow_right (a := 2) (by omega) hk
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := 1) (by omega), Nat.one_mul, Nat.mod_eq_of_lt this]
theorem asr_pos {x : Word} (h : x.msb = false) : x.sshiftRight 31 = 0#32 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_msb_cond, h]
  have : x.toNat < 2 ^ 31 := by
    rw [BitVec.msb_eq_decide] at h; have := of_decide_eq_false h; simp only [Nat.reduceSub] at this; omega
  simp only [Bool.false_eq_true, ↓reduceIte, Int.shiftRight_eq_div_pow, BitVec.toInt_zero]; omega
theorem asr_neg {x : Word} (h : x.msb = true) : x.sshiftRight 31 = 4294967295#32 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_msb_cond, h]
  have : 2 ^ 31 ≤ x.toNat := by
    rw [BitVec.msb_eq_decide] at h; have := of_decide_eq_true h; simp only [Nat.reduceSub] at this; omega
  have hx := x.isLt
  simp only [↓reduceIte, Int.shiftRight_eq_div_pow]
  rw [show (4294967295#32).toInt = -1 by decide]; omega

theorem shr1 {m : Word} : (m >>> 1).toNat = m.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem sub_fits {x m h : Word} (hm : m.toNat = 2 * h.toNat) (hx : x.toNat < m.toNat) (g : h.toNat ≤ x.toNat) :
    (x - h).toNat = x.toNat - h.toNat ∧ (x - h).toNat < h.toNat := by
  have := x.isLt; have := h.isLt
  have e : (x - h).toNat = x.toNat - h.toNat := by rw [BitVec.toNat_sub]; omega
  exact ⟨e, by omega⟩
theorem sub_wraps {x h : Word} (g : x.toNat < h.toNat) (h31 : h.toNat < 2 ^ 31) : 2 ^ 31 ≤ (x - h).toNat := by
  rw [BitVec.toNat_sub]; omega
theorem mi_zero {a : Word} : Cond.mi.holds (subFlags a 0#32 (a - 0#32)) = a.msb := by
  simp only [Cond.holds, subFlags, BitVec.sub_zero]

/-- The half step with a shifted divisor above 2^31, in three pieces. -/
theorem half1 {R0 D N S m one x s0 s1 s2 : Word} {f : Flags} : ∃ f', srun udivCode 7 (0xc0#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, f⟩) =
    some (0xce#32, ⟨1#32 <<< ((31#32 &&& (S - 1#32)).toNat % 256), D, 31#32 &&& (S - 1#32), S - 1#32, m >>> 1, one, x, S - 1#32, s1, s2, f'⟩) := ⟨_, rfl⟩
theorem half2 {one' D y S' m' one x s1 s2 : Word} {f : Flags} : ∃ f', srun udivCode 5 (0xce#32, ⟨one', D, y, S', m', one, x, S', s1, s2, f⟩) =
    some (0xd8#32, ⟨one', D, x - m', (x - m').sshiftRight 31, m', one, x, S', (x - m').sshiftRight 31, one', f'⟩) := ⟨_, rfl⟩
theorem half3 {one' D y a3 S' m' one x : Word} {f : Flags} : srun udivCode 2 (0xd8#32, ⟨one', D, y, a3, m', one, x, S', a3, one', f⟩) =
    some (0xdc#32, ⟨one' &&& ~~~a3, D, y, a3, m', one, x, S', a3, one', subFlags y 0#32 (y - 0#32)⟩) := rfl

theorem cmp2 {R0 D N S m one x s0 s1 s2 : Word} {f : Flags} : srun udivCode 1 (0x74#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, f⟩) =
    some (0x76#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, subFlags x D (x - D)⟩) := rfl
theorem cmp3 {R0 D N S m one x s0 s1 s2 : Word} {f : Flags} : srun udivCode 1 (0xb4#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, f⟩) =
    some (0xb6#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, subFlags m 0#32 (m - 0#32)⟩) := rfl
theorem move3 {R0 D N S m one x s0 s1 s2 : Word} {f : Flags} : srun udivCode 3 (0xb8#32, ⟨R0, D, N, S, m, one, x, s0, s1, s2, f⟩) =
    some (0xbe#32, ⟨one, one, x, S, m, one, x, s0, s1, s2, f⟩) := rfl

section
variable {d n s : Nat} {D N : Word} (hD : D.toNat = d) (hd : 0 < d)
include hD hd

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
      refine .go 3 move3 ?_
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

/-! ### The search for the shift -/

/-- `a` is `n` shifted right by `sh`; the divisor fits into it, but not `2 ^ k` times. -/
def At (n d sh : Nat) (a : Word) (k : Nat) : Prop := a.toNat = n / 2 ^ sh ∧ d ≤ a.toNat ∧ a.toNat < d * 2 ^ k
theorem shr_toNat (a : Word) (w : Nat) : (a >>> w).toNat = a.toNat / 2 ^ w := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem At.yes {n d sh : Nat} {a : Word} (w : Nat) (h : At n d sh a (w + w)) (c : d ≤ (a >>> w).toNat) : At n d (sh + w) (a >>> w) w := by
  refine ⟨?_, c, ?_⟩
  · rw [shr_toNat, h.1, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  · rw [shr_toNat, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), Nat.mul_assoc, ← Nat.pow_add]; exact h.2.2
theorem At.no {n d sh k : Nat} {a : Word} (w : Nat) (h : At n d sh a k) (c : ¬ d ≤ (a >>> w).toNat) : At n d sh a w := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [shr_toNat] at c
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).1 (Nat.lt_of_not_le c)

/-- The parts of the shift are added. -/
theorem sum1 {h1 h2 h3 h4 h5 D N r5 r6 : Word} {f : Flags} : ∃ f', srun udivCode 7 (0x5e#32, ⟨h4, D, N, h3, h5, r5, r6, h3, h2, h1, f⟩) =
    some (0x6c#32, ⟨h2 + h1 + h3 + h4, D, N, h2 + h1 + h3 + h4 + h5, h5, r5, h2 + h1, h3, h2, h1, f'⟩) := ⟨_, rfl⟩
/-- The divisor is shifted and subtracted. -/
theorem sum2 {r0 S D N r4 r6 s0 s1 s2 : Word} {f : Flags} : ∃ f', srun udivCode 4 (0x6c#32, ⟨r0, D, N, S, r4, 1#32, r6, s0, s1, s2, f⟩) =
    some (0x74#32, ⟨r0, D, N, S, D <<< (S.toNat % 256), 1#32 <<< (S.toNat % 256), N - D <<< (S.toNat % 256), s0, s1, s2, f'⟩) := ⟨_, rfl⟩

/-- The last comparison of the search, by 1. -/
theorem cmp1 {h1 h2 h3 h4 a D N r5 s0 : Word} {f : Flags} : srun udivCode 5 (0x50#32, ⟨h4, D, N, h3, a, r5, 0#32, s0, h2, h1, f⟩) =
    some (0x5a#32, ⟨h4, D, N, h3, 1#32, 1#32, 0#32, h3, h2, h1, subFlags D (a >>> 1) (D - a >>> 1)⟩) := rfl

section
variable {d n : Nat} {D N : Word} (hD : D.toNat = d) (hN : N.toNat = n) (hd : 0 < d)
include hD hN hd

theorem ls_t {a : Word} (h : d ≤ a.toNat) : Cond.ls.holds (subFlags D a (D - a)) = true := ls_iff.trans (decide_eq_true (hD ▸ h))
theorem ls_f {a : Word} (h : ¬ d ≤ a.toNat) : Cond.ls.holds (subFlags D a (D - a)) = false := ls_iff.trans (decide_eq_false (hD ▸ h))
theorem hi_f {a : Word} (h : d ≤ a.toNat) : Cond.hi.holds (subFlags D a (D - a)) = false := hi_iff.trans (congrArg (!·) (decide_eq_true (hD ▸ h)))
theorem hi_t {a : Word} (h : ¬ d ≤ a.toNat) : Cond.hi.holds (subFlags D a (D - a)) = true := hi_iff.trans (congrArg (!·) (decide_eq_false (hD ▸ h)))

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

/-! ### The call -/

variable {E : Env} {img : Image} {G : List Seg} {C : List Mm} {Q : (Reg → Word) → List Mm → Prop}

set_option maxHeartbeats 1000000 in
/-- A call of the routine at `t` with a divisor that isn't 0. `o` is the offset of the stack pointer in its segment `j`, less the 32 bytes that
the routine uses. The rest of the run may use only what the routine promises: quotient, remainder and the saved registers. -/
theorem call (hE : E.Ok img G) {t : Word} (hc : HasCode img t udivCode) {j o : Nat} {g : Seg} {c : Mm} {n d a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 sp lr a15 ret : Word}
    {f : Flags} (hd : d ≠ 0#32) (hG : G[j]? = some g) (hC : C[j]? = some c) (hsp : sp = g.at (o + 32)) (room : o + 32 ≤ g.2)
    (align : (g.1.toNat + o) % 4 = 0) (hlr : lr.getLsbD 0 = true) (hret : lr &&& 0xFFFFFFFE#32 = ret)
    (h : ∀ (r2 r3 w0 w1 w2 : Word) (f : Flags), WP E G (regs (n / d) (n % d) r2 r3 a4 a5 a6 a7 a8 a9 a10 a11 a12 sp lr a15) ret f 0
      (C.set j (.wr (o + 8) .w w2 (.wr (o + 4) .w w1 (.wr o .w w0
        (.wr (o + 28) .w lr (.wr (o + 24) .w a7 (.wr (o + 20) .w a6 (.wr (o + 16) .w a5 (.wr (o + 12) .w a4 c))))))))) Q) :
    WP E G (regs n d a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 sp lr a15) t f 0 C Q := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hC
  have at0 : ∀ k i, udivCode[k]? = some (some i) → instr img (t + BitVec.ofNat 32 (2 * k)) = some (i, 2) := hc
  have hdp : 0 < d.toNat := by
    rcases Nat.eq_zero_or_pos d.toNat with e | e
    · exact absurd (BitVec.eq_of_toNat_eq e) hd
    · exact e
  have step : ∀ k i, udivCode[k]? = some (some i) → ∀ p, p = BitVec.ofNat 32 (2 * k) → instr img (t + p) = some (i, 2) := fun k i hi p hp => hp ▸ at0 k i hi
  have next : ∀ p : Word, t + p + 2 = t + (p + 2) := fun p => BitVec.add_assoc ..
  have off : ∀ (x : Nat) (y : Word), g.at (o + x) + y = g.at o + (BitVec.ofNat 32 x + y) := fun x y => by
    simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc]
  have hCj : ∀ m : Mm, (C.set j m)[j]? = some m := fun m => by simp [hj]
  -- prologue
  suffices main : WP E G (regs n d a2 a3 a4 a5 a6 (g.at o + 24#32) a8 a9 a10 a11 a12 (g.at o) lr a15) (t + 6#32) f 0
      (C.set j (wrl C[j] (o + 12) [a4, a5, a6, a7, lr])) Q by
    have i0 := step 0 _ rfl 0#32 rfl
    rw [BitVec.add_zero] at i0
    refine WP.ex hE i0 (EX.stm hE hG hC (off := o + 12) ?_ (by simp only [List.length_cons, List.length_nil]; omega) (by omega) ?_)
    · show sp - 20#32 = _
      rw [hsp, BitVec.sub_eq_add_neg, off]; simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc]; rfl
    simp only [↓reduceIte, mwb, List.length_cons, List.length_nil, List.map]
    rw [upd13, show t + 2 = t + 2#32 from rfl]
    refine WP.ex hE (step 1 _ rfl 2#32 rfl) (EX.alu ?_)
    show WP E G (upd _ 7 (sp - 20#32 + 12#32)) _ f _ _ _
    rw [upd7, show t + 2#32 + 2 = t + 4#32 from BitVec.add_assoc ..]
    refine WP.ex hE (i := .addSp 4294967284#32) (len := 2) (step 2 _ rfl 4#32 rfl) (EX.addSp ?_)
    show WP E G (upd _ 13 (sp - 20#32 + 4294967284#32)) _ _ _ _ _
    rw [upd13, show t + 4#32 + 2 = t + 6#32 from BitVec.add_assoc ..]
    have e1 : sp - 20#32 + 12#32 = g.at o + 24#32 := by
      rw [hsp, BitVec.sub_eq_add_neg, BitVec.add_assoc, off]; rfl
    have e2 : sp - 20#32 + 4294967284#32 = g.at o := by
      rw [hsp, BitVec.sub_eq_add_neg, BitVec.add_assoc, off]; exact BitVec.add_zero _
    rw [e1, e2]
    exact main
  -- the routine
  generalize hc' : wrl C[j] (o + 12) [a4, a5, a6, a7, lr] = c'
  obtain ⟨p, s', hp, hT, hq, hr⟩ := divides (D := d) (N := n) rfl rfl hdp (r2 := a2) (r3 := a3) (r4 := a4) (r5 := a5) (r6 := a6)
    (s0 := c'.load .w o) (s1 := c'.load .w (o + 4)) (s2 := c'.load .w (o + 8)) (f := f)
  have F : Frame G C j g o (g.at o) := ⟨hG, hj, rfl, by omega, align⟩
  refine WP.same (same_set (slots_same (o := o) ⟨n, d, a2, a3, a4, a5, a6, _, _, _, f⟩ rfl rfl rfl)) ?_
  refine To.sound hE F hc hT ?_
  have hq' : s'.r0 = n / d := BitVec.eq_of_toNat_eq (by rw [hq]; exact (BitVec.toNat_udiv ..).symm)
  have hr' : s'.r1 = n % d := BitVec.eq_of_toNat_eq (by rw [hr]; exact (BitVec.toNat_umod ..).symm)
  -- the saved registers are above the three words
  have ld : ∀ x, 12 ≤ x → (s'.mem o c').load .w (o + x) = c'.load .w (o + x) := fun x hx => by
    rw [Mm.load_eq, Mm.load_eq, Small.mem, rdf_wr_ne (by simp only [Size.bytes]; omega), rdf_wr_ne (by simp only [Size.bytes]; omega), rdf_wr_ne (by simp only [Size.bytes]; omega)]
  have at_ : ∀ (x : Nat) (v : Word) (m : Mm), (Mm.wr x .w v m).load .w x = v := fun x v m => by rw [Mm.load_eq]; exact rdf_wr_same ..
  have ne_ : ∀ (x y : Nat) (v : Word) (m : Mm), x + 4 ≤ y ∨ y + 4 ≤ x → (Mm.wr x .w v m).load .w y = m.load .w y := fun x y v m hxy => by
    rw [Mm.load_eq, Mm.load_eq]; exact rdf_wr_ne hxy
  have hw : c' = .wr (o + 28) .w lr (.wr (o + 24) .w a7 (.wr (o + 20) .w a6 (.wr (o + 16) .w a5 (.wr (o + 12) .w a4 C[j])))) := hc'.symm
  have l4 : (s'.mem o c').load .w (o + 12) = a4 := by
    rw [ld _ (by omega), hw, ne_ _ _ _ _ (by omega), ne_ _ _ _ _ (by omega), ne_ _ _ _ _ (by omega), ne_ _ _ _ _ (by omega), at_]
  have l5 : (s'.mem o c').load .w (o + 16) = a5 := by
    rw [ld _ (by omega), hw, ne_ _ _ _ _ (by omega), ne_ _ _ _ _ (by omega), ne_ _ _ _ _ (by omega), at_]
  have l6 : (s'.mem o c').load .w (o + 20) = a6 := by
    rw [ld _ (by omega), hw, ne_ _ _ _ _ (by omega), ne_ _ _ _ _ (by omega), at_]
  have l7 : (s'.mem o c').load .w (o + 24) = a7 := by rw [ld _ (by omega), hw, ne_ _ _ _ _ (by omega), at_]
  have l14 : (s'.mem o c').load .w (o + 28) = lr := by rw [ld _ (by omega), hw, at_]
  -- epilogue, the same at each of the three ends
  have out : ∀ p : Word, instr img (t + p) = some (.addSp 12#32, 2) → instr img (t + (p + 2)) = some (.ldm 13 true false [4, 5, 6, 7] true, 2) →
      WP E G (s'.regs (g.at o + 24#32) a8 a9 a10 a11 a12 (g.at o) lr a15) (t + p) s'.f 0 (C.set j (s'.mem o c')) Q := by
    intro p i1 i2
    refine WP.ex hE i1 (EX.addSp ?_)
    rw [next, Small.regs]
    show WP E G (upd _ 13 (g.at o + 12#32)) _ _ _ _ _
    rw [upd13]
    have e : g.at o + 12#32 = g.at (o + 12) := by simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc]
    rw [e]
    refine WP.ex hE i2 (EX.ldmPc hE hG (hCj _) (off := o + 12) (v := lr) (t := ret) rfl (by simp only [List.length_cons, List.length_nil]; omega) (by omega) l14 hlr hret ?_)
    simp only [↓reduceIte, updl, mwb, Bool.false_eq_true, List.length_cons, List.length_nil]
    show WP E G (upd (upd (upd (upd (upd _ 4 ((s'.mem o c').load .w (o + 12))) 5 ((s'.mem o c').load .w (o + 16))) 6 ((s'.mem o c').load .w (o + 20))) 7
      ((s'.mem o c').load .w (o + 24))) 13 (g.at (o + 12) + 20#32)) _ _ _ _ _
    rw [l4, l5, l6, l7, upd4, upd5, upd6, upd7, upd13, hq', hr', hw, show g.at (o + 12) + 20#32 = sp by
      rw [hsp]; simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc]; rfl]
    exact h _ _ _ _ _ _
  rcases hp with rfl | rfl | rfl
  · exact out _ (step 8 _ rfl _ rfl) (step 9 _ rfl _ rfl)
  · exact out _ (step 63 _ rfl _ rfl) (step 64 _ rfl _ rfl)
  · exact out _ (step 161 _ rfl _ rfl) (step 162 _ rfl _ rfl)

/-- What the linear solver needs to know about a quotient and a remainder by an unknown divisor: if there is a remainder, the divisor is at least 2. -/
theorem quot_facts {x y : Nat} (h : 0 < y) : x % y < y ∧ x / y ≤ x ∧ (x % y = 0 ∨ 2 * (x / y) + 1 ≤ x) := by
  refine ⟨Nat.mod_lt x h, Nat.div_le_self x y, ?_⟩
  rcases Nat.eq_zero_or_pos (x % y) with e | e
  · exact .inl e
  · right
    have h2 : 2 ≤ y := by have := Nat.mod_lt x h; omega
    have e1 := Nat.div_add_mod x y
    have e3 : 2 * (x / y) ≤ y * (x / y) := Nat.mul_le_mul_right _ h2
    omega

/-- `call` with names for the results and the facts about them: words that the rest of the run need not look into. -/
theorem call_named (hE : E.Ok img G) {t : Word} (hc : HasCode img t udivCode) {j o : Nat} {g : Seg} {c : Mm} {n d a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 sp lr a15 ret : Word}
    {f : Flags} (hd : d ≠ 0#32) (hG : G[j]? = some g) (hC : C[j]? = some c) (hsp : sp = g.at (o + 32)) (room : o + 32 ≤ g.2)
    (align : (g.1.toNat + o) % 4 = 0) (hlr : lr.getLsbD 0 = true) (hret : lr &&& 0xFFFFFFFE#32 = ret)
    (h : ∀ (q r r2 r3 w0 w1 w2 : Word) (f : Flags),
      q.toNat = n.toNat / d.toNat → r.toNat = n.toNat % d.toNat → (n - q * d).toNat = r.toNat →
      n.toNat % d.toNat < d.toNat ∧ n.toNat / d.toNat ≤ n.toNat ∧ (n.toNat % d.toNat = 0 ∨ 2 * (n.toNat / d.toNat) + 1 ≤ n.toNat) →
      WP E G (regs q r r2 r3 a4 a5 a6 a7 a8 a9 a10 a11 a12 sp lr a15) ret f 0
      (C.set j (.wr (o + 8) .w w2 (.wr (o + 4) .w w1 (.wr o .w w0
        (.wr (o + 28) .w lr (.wr (o + 24) .w a7 (.wr (o + 20) .w a6 (.wr (o + 16) .w a5 (.wr (o + 12) .w a4 c))))))))) Q) :
    WP E G (regs n d a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 sp lr a15) t f 0 C Q :=
  call hE hc hd hG hC hsp room align hlr hret fun r2 r3 w0 w1 w2 f =>
    h (n / d) (n % d) r2 r3 w0 w1 w2 f (BitVec.toNat_udiv ..) (BitVec.toNat_umod ..) (congrArg BitVec.toNat (sub_udiv_mul n d)) (quot_facts (Nat.pos_of_ne_zero fun e => hd (BitVec.eq_of_toNat_eq e)))

theorem split_word {n d : Word} {m : Nat} (hd : d ≠ 0#32) (hm : d.toNat = m) :
    (n % d).toNat < m ∧ n.toNat = (n / d).toNat * m + (n % d).toNat ∧ n / d * d + n % d = n := by
  subst hm
  have h0 : 0 < d.toNat := Nat.pos_of_ne_zero fun e => hd (BitVec.eq_of_toNat_eq e)
  have h1 := Nat.div_add_mod n.toNat d.toNat
  rw [Nat.mul_comm] at h1
  refine ⟨by rw [BitVec.toNat_umod]; exact Nat.mod_lt _ h0, by rw [BitVec.toNat_umod, BitVec.toNat_udiv, h1], ?_⟩
  rw [← sub_udiv_mul, BitVec.add_comm, BitVec.sub_add_cancel]

/-- `call` for a known divisor `m`. Where a register holds the dividend, it holds `q * m + r` from now on: a program that computes the remainder
from the quotient then gets `r` by linear arithmetic. The registers are given as functions of the dividend. -/
theorem call_split (hE : E.Ok img G) {m : Nat} {e4 e5 e6 e7 e8 e9 e10 e11 : Word → Word} {t : Word} (hc : HasCode img t udivCode) {j o : Nat} {g : Seg} {c : Mm} {n d a2 a3 a12 sp lr a15 ret : Word}
    {f : Flags} (hd : d ≠ 0#32) (hm : d.toNat = m) (hG : G[j]? = some g) (hC : C[j]? = some c) (hsp : sp = g.at (o + 32)) (room : o + 32 ≤ g.2)
    (align : (g.1.toNat + o) % 4 = 0) (hlr : lr.getLsbD 0 = true) (hret : lr &&& 0xFFFFFFFE#32 = ret)
    (h : ∀ (q r r2 r3 w0 w1 w2 : Word) (f : Flags),
      r.toNat < m → n.toNat = q.toNat * m + r.toNat →
      WP E G (regs q r r2 r3 (e4 (q * d + r)) (e5 (q * d + r)) (e6 (q * d + r)) (e7 (q * d + r)) (e8 (q * d + r)) (e9 (q * d + r)) (e10 (q * d + r)) (e11 (q * d + r)) a12 sp lr a15) ret f 0
      (C.set j (.wr (o + 8) .w w2 (.wr (o + 4) .w w1 (.wr o .w w0
        (.wr (o + 28) .w lr (.wr (o + 24) .w (e7 n) (.wr (o + 20) .w (e6 n) (.wr (o + 16) .w (e5 n) (.wr (o + 12) .w (e4 n) c))))))))) Q) :
    WP E G (regs n d a2 a3 (e4 n) (e5 n) (e6 n) (e7 n) (e8 n) (e9 n) (e10 n) (e11 n) a12 sp lr a15) t f 0 C Q := by
  have s := split_word (n := n) hd hm
  refine call hE hc hd hG hC hsp room align hlr hret fun r2 r3 w0 w1 w2 f => ?_
  have h' := h (n / d) (n % d) r2 r3 w0 w1 w2 f s.1 s.2.1
  rw [s.2.2] at h'
  exact h'

/-! ### For the executor -/

/-- The image has `code` from `t` on, as a computation for the kernel. -/
def checkCode (img : Image) (t : Word) : Nat → List (Option Instr) → Bool
  | _, [] => true
  | k, x :: xs => (match x with | none => false | some i => decide (instr img (t + BitVec.ofNat 32 (2 * k)) = some (i, 2))) && checkCode img t (k + 1) xs

theorem hasCode_of {img : Image} {t : Word} {code : List (Option Instr)} (h : checkCode img t 0 code = true) : HasCode img t code := by
  have key : ∀ (code : List (Option Instr)) (b : Nat), checkCode img t b code = true → ∀ k i, code[k]? = some (some i) →
      instr img (t + BitVec.ofNat 32 (2 * (b + k))) = some (i, 2) := by
    intro code
    induction code with
    | nil => intro b _ k i hi; simp at hi
    | cons x xs ih =>
      intro b hb k i hi
      simp only [checkCode, Bool.and_eq_true] at hb
      cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; simpa using hb.1
      | succ k =>
        simp only [List.getElem?_cons_succ] at hi
        have := ih (b + 1) hb.2 k i hi
        rwa [show b + 1 + k = b + (k + 1) by omega] at this
  intro k i hi
  have := key code 0 h k i hi
  rwa [Nat.zero_add] at this

/-- The absolute value as compilers write it without a branch. -/
def absw (x : Word) : Word := (x ^^^ x.sshiftRight 31) - x.sshiftRight 31
theorem absw_pos {x : Word} (h : x.msb = false) : absw x = x := by rw [absw, asr_pos h, BitVec.xor_zero, BitVec.sub_zero]
theorem absw_neg {x : Word} (h : x.msb = true) : absw x = -x := by
  rw [absw, asr_neg h, show (4294967295#32 : Word) = BitVec.allOnes 32 by decide, BitVec.xor_allOnes, BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]
  rfl

theorem absw_ne {d y : Word} (h : d = absw y) (hy : y ≠ 0#32) : d ≠ 0#32 := by
  subst h
  cases hs : y.msb
  · rw [absw_pos hs]; exact hy
  · rw [absw_neg hs]; intro e
    have := congrArg BitVec.toNat e
    have h0 : y.toNat ≠ 0 := fun h => hy (BitVec.eq_of_toNat_eq h)
    have := y.isLt
    rw [BitVec.toNat_neg] at *; simp only [BitVec.toNat_ofNat] at *; omega

/-- Quotient and remainder of absolute values, by the signs, in terms of the signed division. -/
theorem abs_div {x y : Word} {a b : Bool} (hx : x.msb = a) (hy : y.msb = b) :
    absw x / absw y = (bif a == b then x.sdiv y else -x.sdiv y) ∧ absw x % absw y = (bif a then -x.srem y else x.srem y) := by
  subst hx hy
  cases hx : x.msb <;> cases hy : y.msb <;>
    simp only [absw_pos, absw_neg, hx, hy, BitVec.sdiv, BitVec.srem, BitVec.neg_neg, BitVec.udiv_eq, BitVec.umod_eq, beq_self_eq_true, Bool.cond_true, Bool.cond_false] <;>
    exact ⟨by simp, by simp⟩

section
variable {n d x y : Word} (hn : n = absw x) (hd : d = absw y)
include hn hd
theorem abs_pp (hx : x.msb = false) (hy : y.msb = false) : n / d = x.sdiv y ∧ n % d = x.srem y := by subst hn hd; exact abs_div hx hy
theorem abs_pn (hx : x.msb = false) (hy : y.msb = true) : n / d = -x.sdiv y ∧ n % d = x.srem y := by subst hn hd; exact abs_div hx hy
theorem abs_np (hx : x.msb = true) (hy : y.msb = false) : n / d = -x.sdiv y ∧ n % d = -x.srem y := by subst hn hd; exact abs_div hx hy
theorem abs_nn (hx : x.msb = true) (hy : y.msb = true) : n / d = x.sdiv y ∧ n % d = -x.srem y := by subst hn hd; exact abs_div hx hy
end

/-- The state at the return with the results written in another way. -/
theorem results {E : Env} {G : List Seg} {C : List Mm} {Q : (Reg → Word) → List Mm → Prop} {n d q r a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 pc : Word} {f : Flags}
    (h : n / d = q ∧ n % d = r) (hw : WP E G (regs q r a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) pc f 0 C Q) :
    WP E G (regs (n / d) (n % d) a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) pc f 0 C Q := by
  rw [h.1, h.2]; exact hw

end CortexM.Prove.Udiv
