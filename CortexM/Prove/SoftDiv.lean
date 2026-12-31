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
theorem ls_iff : Cond.ls.holds (subFlags a b (a - b)) = decide (a.toNat ≤ b.toNat) := by
  simp only [Cond.holds, subFlags, BitVec.le_def]
  by_cases h : a = b
  · subst h; simp
  · have h1 : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    have h2 : (a - b == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro e
      exact h (by have := congrArg (· + b) e; simpa using this)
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
    exact h (by have := congrArg (· + b) e; simpa using this)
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
theorem step_yes {m x : Word} (hm : m.toNat < 2 ^ 31) (hx : x.toNat < m.toNat) (h : m.toNat ≤ 2 * x.toNat + 1) :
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
    exact .br false rfl rfl h2 (.go 3 rfl (h _ _ _ _ _ _ h1 (sub1_lt hv)))
  · obtain ⟨h1, h2⟩ := step_no hm hv hc
    exact .br true rfl rfl h2 (h _ _ _ _ _ _ h1 (sub1_lt hv))
theorem take4 (h : Stay q r a0 a1 a3 m c 0x14c#32 (sub1 m.toNat v)) : Take q r a0 a1 a3 m c 0x17a#32 v := by
  intro r5 x s0 s1 s2 f hx hv; subst hx
  refine .go 3 rfl ?_
  by_cases hc : m.toNat ≤ 2 * x.toNat + 1
  · obtain ⟨h1, h2⟩ := step_yes hm hv hc
    exact .br false rfl rfl h2 (.go 2 rfl (h _ _ _ _ _ _ h1 (sub1_lt hv)))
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
end

end CortexM.Prove
