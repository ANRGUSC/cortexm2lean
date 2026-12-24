import CortexM.Core

namespace CortexM

@[simp] theorem State.write_same (s : State) (r : Reg) (v : Word) :
    (s.write r v).regs r = v := by simp [State.write]

theorem State.write_other (s : State) (r q : Reg) (v : Word) (h : q ≠ r) :
    (s.write r v).regs q = s.regs q := by simp [State.write, h]

@[simp] theorem step_pc (i : Instr) (s : State) :
    (step i s).pc = s.pc + 2 := rfl

/-- Frame theorem over all modeled instructions and arbitrary input states. -/
theorem step_preserves_other (i : Instr) (s : State) (q : Reg)
    (h : i.destination ≠ some q) : (step i s).regs q = s.regs q := by
  cases i <;>
    simp_all [step, exec, Instr.destination, compare, arith, setNZ, shiftDest, State.write,
      ne_comm]

/-- A successful decoded transition has an exact decoded instruction and
step result; unsupported input cannot witness a transition. -/
theorem stepWord_sound {w : Halfword} {s t : State} (h : stepWord w s = some t) :
    ∃ i, decode w = some i ∧ step i s = t := by
  unfold stepWord at h
  split at h
  · contradiction
  · cases hd : decode w with
    | none => simp [hd] at h
    | some i => exact ⟨i, rfl, by simpa [hd] using h⟩

theorem stepWord_reject (w : Halfword) (s : State) (h : decode w = none) :
    stepWord w s = none := by
  unfold stepWord
  split <;> simp_all

theorem stepWord_pc {w : Halfword} {s t : State} (h : stepWord w s = some t) :
    t.pc = s.pc + 2 := by
  obtain ⟨i, _, hi⟩ := stepWord_sound h
  rw [← hi, step_pc]

/-- Halfword alignment is invariant under every modeled transition. -/
theorem stepWord_aligned {w : Halfword} {s t : State} (h : stepWord w s = some t) :
    t.pc.getLsbD 0 = false := by
  have hs : s.pc.getLsbD 0 = false := by
    by_cases ha : s.pc.getLsbD 0
    · simp [stepWord, ha] at h
    · simpa using ha
  rw [stepWord_pc h]
  change s.pc.toNat.testBit 0 = false at hs
  change (s.pc + 2).toNat.testBit 0 = false
  rw [← Nat.mod_two_eq_zero_iff_testBit_zero] at hs ⊢
  rw [BitVec.toNat_add]
  change ((s.pc.toNat + 2) % 4294967296) % 2 = 0
  omega

/-- Exact compositional law: successful concatenation cannot skip a failed
prefix; this does not require a totality assumption. -/
theorem runWords_append (xs ys : List Halfword) (s : State) :
    runWords (xs ++ ys) s = (runWords xs s).bind (runWords ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.cons_append, runWords]
    cases hw : stepWord w s with
    | none => rfl
    | some t => exact ih t

/-- A decoded sequence always runs under the explicitly modeled alignment
condition. This is totality of the register-only model, not of hardware. -/
theorem runWords_complete (ws : List Halfword) (s : State)
    (hAligned : s.pc.getLsbD 0 = false)
    (hDecode : ∀ w ∈ ws, ∃ i, decode w = some i) :
    ∃ t, runWords ws s = some t := by
  induction ws generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons w ws ih =>
    obtain ⟨i, hd⟩ := hDecode w (by simp)
    have hstep : stepWord w s = some (step i s) := by
      unfold stepWord
      rw [hAligned]
      simp [hd]
    obtain ⟨t, ht⟩ := ih (step i s) (stepWord_aligned hstep)
      (fun w hw => hDecode w (by simp [hw]))
    exact ⟨t, by simp [runWords, hstep, ht]⟩

/-- A successful sequence advances PC by its exact byte length modulo 2^32. -/
theorem runWords_pc {ws : List Halfword} {s t : State}
    (h : runWords ws s = some t) : t.pc = s.pc + BitVec.ofNat 32 (2 * ws.length) := by
  induction ws generalizing s with
  | nil =>
    simp [runWords] at h
    subst t
    simp
  | cons w ws ih =>
    cases hw : stepWord w s with
    | none => simp [runWords, hw] at h
    | some mid =>
      have ht : runWords ws mid = some t := by simpa [runWords, hw] using h
      rw [ih ht, stepWord_pc hw, List.length_cons, Nat.mul_add, BitVec.ofNat_add]
      rw [BitVec.add_assoc, BitVec.add_comm (2 : Word)]
      rfl

/-- Every successful sequence consists exclusively of decoded instructions. -/
theorem runWords_all_decoded {ws : List Halfword} {s t : State}
    (h : runWords ws s = some t) : ∀ w ∈ ws, ∃ i, decode w = some i := by
  induction ws generalizing s with
  | nil => simp
  | cons w ws ih =>
    cases hw : stepWord w s with
    | none => simp [runWords, hw] at h
    | some mid =>
      have htail : runWords ws mid = some t := by simpa [runWords, hw] using h
      intro q hq
      rcases List.mem_cons.mp hq with hq | hq
      · subst q
        obtain ⟨i, hi, _⟩ := stepWord_sound hw
        exact ⟨i, hi⟩
      · exact ih htail q hq

/-- All successful words preserve any register not written by their decoded
instruction. -/
theorem runWords_frame {ws : List Halfword} {s t : State} {q : Reg}
    (h : runWords ws s = some t)
    (hf : ∀ w ∈ ws, ∀ i, decode w = some i → i.destination ≠ some q) :
    t.regs q = s.regs q := by
  induction ws generalizing s with
  | nil => simp [runWords] at h; rw [← h]
  | cons w ws ih =>
    cases hw : stepWord w s with
    | none => simp [runWords, hw] at h
    | some mid =>
      obtain ⟨i, hd, hi⟩ := stepWord_sound hw
      have hframe : mid.regs q = s.regs q := by
        rw [← hi]
        exact step_preserves_other i s q (hf w (by simp) i hd)
      have htail : runWords ws mid = some t := by simpa [runWords, hw] using h
      exact (ih htail (fun x hx j hj => hf x (by simp [hx]) j hj)).trans hframe

/-- Models the two actual 16-bit words for ADDS r0,#1 and LSLS r0,r0,#1.
Proven for every 32-bit entry value (including wraparound). The Option
result explicitly witnesses execution, rather than supplying a fallback. -/
theorem add_then_scale (x : Word) :
    (runWords [0x3001, 0x0040] {State.zero with regs := fun _ => x}).map
      (fun final => final.regs 0) = some ((x+1) <<< (1 : Nat)) := by
  simp [runWords, stepWord, State.zero, decode, regAt, step, exec, arith, shiftDest,
    setNZ, State.write, lsl]

/-- CMP never writes registers. -/
theorem cmp_preserves_regs (s : State) (rn rm : Reg) :
    (step (.cmpReg rn rm) s).regs = s.regs := rfl

/-- Low-register MOVS preserves carry and overflow. -/
theorem mov_reg_preserves_cv (s : State) (rd rm : Reg) :
    (step (.movReg rd rm) s).flags.c = s.flags.c ∧
    (step (.movReg rd rm) s).flags.v = s.flags.v := ⟨rfl, rfl⟩

/-- Addition and CMP carry/overflow boundary results, checked by reduction. -/
theorem max_unsigned_plus_one :
    (step (.addImm 0 1) {State.zero with regs := fun _ => 0xffffffff}).flags =
      ⟨false, true, true, false⟩ := rfl

theorem max_signed_plus_one :
    (step (.addImm 0 1) {State.zero with regs := fun _ => 0x7fffffff}).flags =
      ⟨true, false, false, true⟩ := rfl

theorem zero_cmp_one_borrows :
    (step (.cmpImm 0 1) State.zero).flags = ⟨true, false, false, false⟩ := rfl

end CortexM
