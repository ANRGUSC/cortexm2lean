import CortexM.Machine.Lemmas
/-!
Runs of a program that never returns, and the rules that put block contracts together.

* `Path cfg P n s t`: `n` instructions lead from `s` to `t`, and `P` holds before each of them.
* `Within cfg P N s Q`: at most `N` instructions lead from `s` to a state with `Q`. This is a total
  correctness contract with a time bound: every instruction on the way has a next state, so nothing
  faults.
* `Within.seq` chains blocks, `Within.count` is the rule for a counting loop, `forever` the one for an
  endless loop. They use the contracts of the parts only.
* `step_trace`: an instruction only appends to the trace, so what was observed stays observed.
-/
namespace CortexM.Machine

/-- `n` instructions from `s` to `t`, with `P` before each of them. -/
def Path (cfg : Config) (P : State → Prop) : Nat → State → State → Prop
  | 0, s, t => s = t
  | n + 1, s, t => P s ∧ ∃ u, step cfg s = .next u ∧ Path cfg P n u t

/-- No condition on the states of a path. -/
def Any : State → Prop := fun _ => True

/-- At most `N` instructions, with `P` before each, lead from `s` to a state with `Q`. -/
def Within (cfg : Config) (P : State → Prop) (N : Nat) (s : State) (Q : State → Prop) : Prop :=
  ∃ n, n ≤ N ∧ ∃ t, Path cfg P n s t ∧ Q t

variable {cfg : Config} {P P' Q R : State → Prop} {m n N M : Nat} {s t u : State}

/-! ### Paths -/

theorem Path.trans (h : Path cfg P m s t) (h' : Path cfg P n t u) : Path cfg P (m + n) s u := by
  induction m generalizing s with
  | zero => cases h; simpa using h'
  | succ m ih =>
    obtain ⟨hp, v, hs, h⟩ := h
    rw [Nat.add_right_comm]; exact ⟨hp, v, hs, ih h⟩

theorem Path.mono (hP : ∀ x, P x → P' x) (h : Path cfg P n s t) : Path cfg P' n s t := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => obtain ⟨hp, v, hs, h⟩ := h; exact ⟨hP _ hp, v, hs, ih h⟩

theorem Path.any (h : Path cfg P n s t) : Path cfg Any n s t := h.mono fun _ _ => trivial

/-- The machine is deterministic. -/
theorem Path.det (h : Path cfg P n s t) (h' : Path cfg P' n s u) : t = u := by
  induction n generalizing s with
  | zero => cases h; cases h'; rfl
  | succ n ih =>
    obtain ⟨-, v, hs, h⟩ := h; obtain ⟨-, w, hs', h'⟩ := h'
    rw [hs] at hs'; cases hs'; exact ih h h'

/-- A path splits at every instruction boundary. -/
theorem Path.split (h : Path cfg P (m + n) s u) : ∃ t, Path cfg P m s t ∧ Path cfg P n t u := by
  induction m generalizing s with
  | zero => exact ⟨s, rfl, by simpa using h⟩
  | succ m ih =>
    rw [Nat.add_right_comm] at h
    obtain ⟨hp, v, hs, h⟩ := h
    obtain ⟨t, h1, h2⟩ := ih h
    exact ⟨t, ⟨hp, v, hs, h1⟩, h2⟩

/-- The first state with `Q` is unique, whatever the number of instructions before it. -/
theorem Path.first_det (h : Path cfg (fun x => ¬ Q x) m s t) (ht : Q t)
    (h' : Path cfg (fun x => ¬ Q x) n s u) (hu : Q u) : m = n ∧ t = u := by
  induction m generalizing s n with
  | zero =>
    cases h
    cases n with
    | zero => cases h'; exact ⟨rfl, rfl⟩
    | succ n => exact absurd ht h'.1
  | succ m ih =>
    cases n with
    | zero => cases h'; exact absurd hu h.1
    | succ n =>
      obtain ⟨-, v, hs, h⟩ := h; obtain ⟨-, w, hs', h'⟩ := h'
      rw [hs] at hs'; cases hs'
      obtain ⟨e, e'⟩ := ih h h'; exact ⟨by rw [e], e'⟩

/-! ### Block contracts -/

theorem Within.done (h : Q s) : Within cfg P N s Q := ⟨0, Nat.zero_le _, s, rfl, h⟩

/-- The property of the next state, `False` if there is none. -/
def Result.andThen : Result → (State → Prop) → Prop
  | .next t, k => k t
  | _, _ => False

@[simp] theorem andThen_next (t : State) (k : State → Prop) : (Result.next t).andThen k = k t := rfl

theorem Result.of_andThen {r : Result} {k : State → Prop} (h : r.andThen k) : ∃ t, r = .next t ∧ k t := by
  cases r with
  | next t => exact ⟨t, rfl, h⟩
  | _ => exact h.elim

/-- Symbolic execution of one instruction. -/
theorem Within.next (hp : P s) (h : (step cfg s).andThen fun t => Within cfg P N t Q) :
    Within cfg P (N + 1) s Q := by
  cases hs : step cfg s with
  | next t =>
    rw [hs] at h
    obtain ⟨n, hn, u, h, hq⟩ := h
    exact ⟨n + 1, by omega, u, ⟨hp, t, hs, h⟩, hq⟩
  | _ => rw [hs] at h; exact h.elim

theorem Within.mono (h : Within cfg P N s Q) (hN : N ≤ M) (hP : ∀ x, P x → P' x) (hQ : ∀ x, Q x → R x) :
    Within cfg P' M s R := by
  obtain ⟨n, hn, t, h, hq⟩ := h; exact ⟨n, by omega, t, h.mono hP, hQ _ hq⟩

theorem Within.post (h : Within cfg P N s Q) (hQ : ∀ x, Q x → R x) : Within cfg P N s R :=
  h.mono (Nat.le_refl _) (fun _ => id) hQ

/-- One block after another. -/
theorem Within.seq (h : Within cfg P N s Q) (h' : ∀ t, Q t → Within cfg P M t R) :
    Within cfg P (N + M) s R := by
  obtain ⟨n, hn, t, h, hq⟩ := h
  obtain ⟨m, hm, u, h1, hr⟩ := h' t hq
  exact ⟨n + m, by omega, u, h.trans h1, hr⟩

/-- A counting loop: `I i` with `i` rounds to go, each at most `B` instructions. -/
theorem Within.count (I : Nat → State → Prop) (B : Nat)
    (body : ∀ i s, I (i + 1) s → Within cfg P B s (I i)) :
    ∀ k s, I k s → Within cfg P (k * B) s (I 0) := by
  intro k
  induction k with
  | zero => exact fun s h => .done h
  | succ k ih =>
    intro s h
    refine ((body k s h).seq (ih)).mono ?_ (fun _ => id) (fun _ => id)
    rw [Nat.add_mul]; omega

/-! ### The trace -/

theorem load_trace {st sz a v} (h : s.load cfg st sz a = .ok (v, t)) :
    t.trace = s.trace ∧ t.dev = s.dev ∧ t.sys = s.sys := by
  unfold State.load at h
  repeat' split at h
  all_goals first | cases h; exact ⟨rfl, rfl, rfl⟩ | cases h

theorem store_trace {st sz a v} (h : s.store cfg st sz a v = .ok t) : s.trace <+: t.trace := by
  unfold State.store at h
  repeat' split at h
  all_goals first | (cases h; exact List.prefix_rfl) | (cases h; exact List.prefix_append _ _) | cases h

theorem loadRegs_trace : ∀ {is : List Reg} {s : State} {a : Word} {t : State},
    s.loadRegs cfg a is = .ok t → t.trace = s.trace
  | [], _, _, _, h => by cases h; rfl
  | i :: is, s, a, t, h => by
    unfold State.loadRegs at h
    split at h
    · cases h
    · rename_i hl; exact (loadRegs_trace h).trans (load_trace hl).1

theorem storeWords_trace : ∀ {vs : List Word} {s : State} {a : Word} {t : State},
    s.storeWords cfg a vs = .ok t → s.trace <+: t.trace
  | [], _, _, _, h => by cases h; exact List.prefix_rfl
  | v :: vs, s, a, t, h => by
    unfold State.storeWords at h
    split at h
    · cases h
    · rename_i hl; exact (store_trace hl).trans (storeWords_trace h)

theorem exceptionReturn_trace {v} (h : exceptionReturn cfg v s = .next t) : t.trace = s.trace := by
  unfold exceptionReturn at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  rename_i h3
  repeat' split at h
  all_goals first
    | (cases h; exact (load_trace h3).1.trans ((load_trace h2).1.trans (loadRegs_trace h1)))
    | cases h

theorem bxTo_trace {v} (h : bxTo cfg v s = .next t) : t.trace = s.trace := by
  unfold bxTo at h
  split at h
  · exact exceptionReturn_trace h
  · split at h
    · cases h; rfl
    · cases h

@[simp] theorem wb_trace (a : Addr) (s t : State) : (a.wb s t).trace = t.trace := by
  cases a <;> rfl

@[simp] theorem selSp_trace (s : State) (b) : (s.selSp b).trace = s.trace := by
  unfold State.selSp; split <;> rfl

@[simp] theorem msr_trace (s : State) (k v) : (msrExec cfg s k v).trace = s.trace := by
  unfold msrExec
  repeat' split
  all_goals first | rfl | exact selSp_trace _ _ | (dsimp only; split <;> first | rfl | exact selSp_trace _ _)

@[simp] theorem cps_trace (s : State) (d i f) : (cpsExec cfg s d i f).trace = s.trace := by
  unfold cpsExec; split <;> rfl

theorem exec_trace {i len} (h : exec cfg i len s = .next t) : s.trace <+: t.trace := by
  have stop : s.trace = t.trace → s.trace <+: t.trace := fun e => e ▸ List.prefix_rfl
  cases i
  case ldr =>
    simp only [exec] at h
    split at h
    · cases h
    rename_i hl
    have e := (load_trace hl).1
    repeat' split at h
    all_goals first
      | (have := bxTo_trace h; exact stop (by rw [this, wb_trace, e]))
      | (cases h; exact stop (by simp [State.wr, e]))
      | cases h
  case str =>
    simp only [exec] at h
    split at h
    · cases h
    rename_i hl
    cases h; simpa using store_trace hl
  case ldrd =>
    simp only [exec] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i hl
    cases h; exact stop (by simp [loadRegs_trace hl])
  case strd =>
    simp only [exec] at h
    split at h
    · cases h
    rename_i hl
    cases h; simpa using storeWords_trace hl
  case ldm =>
    simp only [exec] at h
    split at h
    · cases h
    rename_i hl
    have e := loadRegs_trace hl
    split at h
    · split at h
      · cases h
      rename_i hv
      have e2 := (load_trace hv).1
      refine stop ?_
      rw [bxTo_trace h, e2]; split <;> simp [e]
    · cases h; refine stop ?_; split <;> simp [e]
  case stm =>
    simp only [exec] at h
    split at h
    · cases h
    rename_i hl
    cases h
    have := storeWords_trace hl
    split <;> simpa using this
  case ldrex =>
    simp only [exec] at h
    split at h
    · cases h
    rename_i hl
    cases h; exact stop (by simp [(load_trace hl).1])
  case strex =>
    simp only [exec] at h
    split at h
    · cases h
    split at h
    · cases h; exact List.prefix_rfl
    split at h
    · cases h
    split at h
    · cases h
    rename_i hl
    cases h; have := store_trace hl; simpa using this
  case tb =>
    simp only [exec] at h
    split at h
    · cases h
    rename_i hl
    cases h; exact stop (by simp [(load_trace hl).1])
  case bx => exact stop (bxTo_trace h).symm
  all_goals
    simp only [exec] at h
    repeat' split at h
    all_goals first
      | (cases h; exact stop (by simp [State.wr]))
      | cases h

theorem issue_trace {i len} (h : issue cfg i len s = .next t) : s.trace <+: t.trace := by
  unfold issue at h
  split at h
  · exact exec_trace h
  unfold execIt at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · exact exec_trace (s := { s with it := itAdvance s.it }) h
  · cases h; exact List.prefix_rfl

/-- An instruction only appends to the trace. -/
theorem step_trace (h : step cfg s = .next t) : s.trace <+: t.trace := by
  unfold step at h
  repeat' split at h
  all_goals first | cases h | exact issue_trace h

/-- If an event is not in the trace at the end of a path, it was not there before. -/
theorem Path.without {e : Ev} (h : Path cfg P n s t) (ht : e ∉ t.trace) :
    Path cfg (fun x => e ∉ x.trace) n s t := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    obtain ⟨hp, u, hs, h⟩ := h
    refine ⟨fun hm => ht (((step_trace hs).trans ?_).subset hm), u, hs, ih h⟩
    clear ih ht hs hp
    induction n generalizing u with
    | zero => cases h; exact List.prefix_rfl
    | succ n ih => obtain ⟨-, v, hs, h⟩ := h; exact (step_trace hs).trans (ih v h)

theorem Path.trace (h : Path cfg P n s t) : s.trace <+: t.trace := by
  induction n generalizing s with
  | zero => cases h; exact List.prefix_rfl
  | succ n ih => obtain ⟨-, v, hs, h⟩ := h; exact (step_trace hs).trans (ih h)

/-! ### Endless loops -/

/-- A block that changes something has a first instruction. -/
theorem Within.first {α : Type} (f : State → α) (h : Within cfg P N s Q) (hne : ∀ t, Q t → f s ≠ f t) :
    ∃ t, step cfg s = .next t ∧ Within cfg P N t Q := by
  obtain ⟨n, hn, u, h, hq⟩ := h
  cases n with
  | zero => cases h; exact absurd rfl (hne _ hq)
  | succ n => obtain ⟨-, t, hs, h⟩ := h; exact ⟨t, hs, n, by omega, u, h, hq⟩

/-- An endless loop: from every state with `I` some instructions, at least one, lead to a state with
`I` again. Then every number of instructions can be executed, and `I` comes back after any of them. -/
theorem forever (I : State → Prop) (B : Nat)
    (body : ∀ s, I s → ∃ t, step cfg s = .next t ∧ Within cfg Any B t I) :
    ∀ m s, Within cfg Any B s I → ∃ t, Path cfg Any m s t ∧ Within cfg Any B t I := by
  intro m
  induction m with
  | zero => exact fun s h => ⟨s, rfl, h⟩
  | succ m ih =>
    rintro s ⟨n, hn, t, h, hi⟩
    cases n with
    | zero =>
      cases h
      obtain ⟨u, hs, hu⟩ := body s hi
      obtain ⟨v, h1, h2⟩ := ih u hu
      exact ⟨v, ⟨trivial, u, hs, h1⟩, h2⟩
    | succ n =>
      obtain ⟨-, u, hs, h⟩ := h
      obtain ⟨v, h1, h2⟩ := ih u ⟨n, by omega, t, h, hi⟩
      exact ⟨v, ⟨trivial, u, hs, h1⟩, h2⟩

end CortexM.Machine
