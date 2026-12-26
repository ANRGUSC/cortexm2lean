import CortexM.Machine.Exec

/-!
Lemmas that proofs over compiled code start from: a step at a ROM address without fetch or
decoding, conditions after a comparison, and composition of runs.
-/
namespace CortexM.Machine

/-! ### Steps from ROM -/

/-- The instruction at a ROM address and its size. Depends only on the configuration, so
`by decide +kernel` computes it. -/
def instrAt (cfg : Config) (a : Word) : Option (Instr × Word) :=
  if a.getLsbD 0 || cfg.kindAt a 2 != some .rom then none else
  let w1 := cfg.rom (a + 1) ++ cfg.rom a
  if isWide w1 then
    if cfg.kindAt (a + 2) 2 != some .rom then none else
    (decode cfg.profile w1 (cfg.rom (a + 2 + 1) ++ cfg.rom (a + 2))).map (·, 4)
  else (decode cfg.profile w1 0).map (·, 2)

theorem step_eq_issue {cfg : Config} {s : State} {i : Instr} {len : Word}
    (h : instrAt cfg s.pc = some (i, len)) : step cfg s = issue cfg i len s := by
  unfold instrAt at h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  split at h
  · cases h
  · rename_i h0
    have h1 : s.pc.getLsbD 0 = false := by
      cases e : s.pc.getLsbD 0 <;> simp_all
    have h2 : cfg.kindAt s.pc 2 = some .rom := by
      by_cases e : cfg.kindAt s.pc 2 = some .rom <;> simp_all
    have f1 : fetch cfg s.mem s.pc = some (cfg.rom (s.pc + 1) ++ cfg.rom s.pc) := by
      simp only [fetch, h2]
    simp only [step, h1, f1]
    split at h
    · rename_i hw
      split at h
      · cases h
      · rename_i h3
        have h3 : cfg.kindAt (s.pc + 2) 2 = some .rom := by simpa using h3
        have f2 : fetch cfg s.mem (s.pc + 2) =
            some (cfg.rom (s.pc + 2 + 1) ++ cfg.rom (s.pc + 2)) := by simp only [fetch, h3]
        simp only [hw, f2]
        cases hd : decode cfg.profile (cfg.rom (s.pc + 1) ++ cfg.rom s.pc)
          (cfg.rom (s.pc + 2 + 1) ++ cfg.rom (s.pc + 2)) with
        | none => rw [hd] at h; cases h
        | some j => rw [hd] at h; cases h; simp
    · rename_i hw
      simp only [hw]
      cases hd : decode cfg.profile (cfg.rom (s.pc + 1) ++ cfg.rom s.pc) 0 with
      | none => rw [hd] at h; cases h
      | some j => rw [hd] at h; cases h; simp

/-- The usual case: known address, no IT block. -/
theorem step_at {cfg : Config} {s : State} {a : Word} {i : Instr} {len : Word}
    (h : instrAt cfg a = some (i, len)) (hp : s.pc = a) (hi : s.it = 0) :
    step cfg s = exec cfg i len s := by
  rw [step_eq_issue (hp ▸ h), issue, hi]; simp

/-! ### Runs -/

theorem run_stop (cfg : Config) (stop : Word) (n : Nat) {s : State} (h : s.pc = stop) :
    run cfg stop n s = .done s := by cases n <;> simp [run, h]

theorem run_step {cfg : Config} {stop : Word} {n : Nat} {s t : State} (h : s.pc ≠ stop)
    (hs : step cfg s = .next t) : run cfg stop (n + 1) s = run cfg stop n t := by
  simp [run, h, hs]

/-- `n` steps, none of them from the address `stop`. -/
inductive Steps (cfg : Config) (stop : Word) : Nat → State → State → Prop
  | refl (s) : Steps cfg stop 0 s s
  | step {n s t u} : s.pc ≠ stop → step cfg s = .next t → Steps cfg stop n t u →
      Steps cfg stop (n + 1) s u

theorem Steps.trans {cfg stop m n s t u} (h : Steps cfg stop m s t) (h' : Steps cfg stop n t u) :
    Steps cfg stop (m + n) s u := by
  induction h with
  | refl => simpa using h'
  | step a b _ ih => rw [Nat.add_right_comm]; exact .step a b (ih h')

theorem Steps.run {cfg stop n s t} (h : Steps cfg stop n s t) (k : Nat) :
    Machine.run cfg stop (n + k) s = Machine.run cfg stop k t := by
  induction h with
  | refl => simp
  | step a b _ ih => rw [Nat.add_right_comm, run_step a b, ih]

/-- More fuel does not change a finished run. -/
theorem run_mono {cfg stop} : ∀ {n s t}, run cfg stop n s = .done t → ∀ k,
    run cfg stop (n + k) s = .done t := by
  intro n
  induction n with
  | zero =>
    intro s t h k
    simp only [run] at h
    split at h
    · rename_i hp; cases h; exact run_stop _ _ _ hp
    · cases h
  | succ n ih =>
    intro s t h k
    rw [Nat.add_right_comm]
    simp only [run] at h ⊢
    split
    · rename_i hp; simpa [hp] using h
    · rename_i hp
      simp only [hp] at h
      cases hs : step cfg s <;> simp_all

/-! ### Conditions after CMP `a, b` -/

@[simp] theorem sub_z (a b : Word) : (subFlags a b (a - b)).z = decide (a = b) := by
  simp only [subFlags]
  by_cases h : a = b
  · simp [h]
  · have : ¬ a - b = 0#32 := by
      intro e; apply h
      have := congrArg (· + b) e
      simpa [BitVec.sub_add_cancel] using this
    simpa [h] using this

theorem cmp_eq (a b : Word) : Cond.eq.holds (subFlags a b (a - b)) = decide (a = b) := by
  simp [Cond.holds]
theorem cmp_ne (a b : Word) : Cond.ne.holds (subFlags a b (a - b)) = !decide (a = b) := by
  simp [Cond.holds]
theorem cmp_cs (a b : Word) : Cond.cs.holds (subFlags a b (a - b)) = decide (b ≤ a) := rfl
theorem cmp_cc (a b : Word) : Cond.cc.holds (subFlags a b (a - b)) = decide (a < b) := by
  simp only [Cond.holds, subFlags, BitVec.le_def, BitVec.lt_def]
  by_cases h : b.toNat ≤ a.toNat <;> simp [h] <;> omega
theorem cmp_hi (a b : Word) : Cond.hi.holds (subFlags a b (a - b)) = decide (b < a) := by
  simp only [Cond.holds, sub_z]
  simp only [subFlags, BitVec.le_def, BitVec.lt_def, ← BitVec.toNat_inj]
  by_cases h : b.toNat ≤ a.toNat <;> by_cases h' : a.toNat = b.toNat <;> simp [h, h'] <;> omega
theorem cmp_ls (a b : Word) : Cond.ls.holds (subFlags a b (a - b)) = decide (a ≤ b) := by
  simp only [Cond.holds, sub_z]
  simp only [subFlags, BitVec.le_def, ← BitVec.toNat_inj]
  by_cases h : b.toNat ≤ a.toNat <;> by_cases h' : a.toNat = b.toNat <;> simp [h, h'] <;> omega

theorem sub_n_ne_v (a b : Word) :
    ((subFlags a b (a - b)).n != (subFlags a b (a - b)).v) = a.slt b := by
  have ha := a.isLt; have hb := b.isLt
  simp only [subFlags, BitVec.slt, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide,
    BitVec.toNat_sub]
  by_cases h1 : 2 ^ 31 ≤ a.toNat <;> by_cases h2 : 2 ^ 31 ≤ b.toNat <;>
    by_cases h3 : 2 ^ 31 ≤ (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 <;>
    simp [h1, h2, h3] <;> omega

theorem cmp_lt (a b : Word) : Cond.lt.holds (subFlags a b (a - b)) = a.slt b := sub_n_ne_v a b
theorem cmp_ge (a b : Word) : Cond.ge.holds (subFlags a b (a - b)) = !a.slt b := by
  rw [← sub_n_ne_v]; simp [Cond.holds, bne]
theorem cmp_le (a b : Word) : Cond.le.holds (subFlags a b (a - b)) = a.sle b := by
  simp only [Cond.holds, sub_n_ne_v, sub_z]
  simp only [BitVec.slt, BitVec.sle, ← BitVec.toInt_inj]
  by_cases h : a.toInt = b.toInt <;> simp [h]; omega
theorem cmp_gt (a b : Word) : Cond.gt.holds (subFlags a b (a - b)) = b.slt a := by
  have : Cond.gt.holds (subFlags a b (a - b)) = !Cond.le.holds (subFlags a b (a - b)) := by
    simp only [Cond.holds]
    cases (subFlags a b (a - b)).z <;> cases (subFlags a b (a - b)).n <;>
      cases (subFlags a b (a - b)).v <;> rfl
  rw [this, cmp_le]; simp only [BitVec.slt, BitVec.sle]
  by_cases h : a.toInt ≤ b.toInt <;> simp [h] <;> omega

/-! ### Example: how one instruction unfolds

`adds r0, r1, r2` at 0x100, for any ROM that holds it. -/

example (cfg : Config) (s : State) (h : instrAt cfg 0x100 = some (.alu .add true 0 1 (.r 2), 2))
    (hp : s.pc = 0x100) (hi : s.it = 0) :
    step cfg s = .next { s with
      r := upd s.r 0 (s.r 1 + s.r 2)
      f := addFlags (s.r 1) (s.r 2) false (s.r 1 + s.r 2)
      pc := 0x102 } := by
  rw [step_at h hp hi]
  simp [exec, State.get, Opnd.val, Alu.val, Alu.flags, State.wr, hp, hi]

end CortexM.Machine
