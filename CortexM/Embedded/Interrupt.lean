import CortexM.Embedded.Run
/-!
Runs with interrupts, and the two rules for them.

* `IRun cfg tail sch s t` is the run that a schedule describes. Each entry `(gap, n)` says that `gap`
  instructions run in Thread mode and then exception `n` is taken at that instruction boundary, also
  in the middle of an IT block. Its handler runs until it returns, and the next gap counts from there.
* `handled` is the rule for a handler. It turns the contract of the handler's code (what it changes,
  that it keeps R4 to R11, SP and its stack frame, and that it returns) into the effect of the whole
  exception on the interrupted program: everything but memory, trace and read count is as before.
* `irun_of_contracts` is the rule for the system. It needs a main loop invariant, the effect of each
  exception on it, and a bound on the instructions after which the invariant holds again. It uses
  nothing else of the program, so the code of the parts is not looked at a second time.
-/
namespace CortexM.Machine

/-- Thread mode is left. -/
def InHandler (s : State) : Prop := s.sys.ipsr ≠ 0

/-- Exception `n` is taken in `s`, its handler runs and returns to Thread mode in a state with `Q`. -/
def Handled (cfg : Config) (n : Nat) (s : State) (Q : State → Prop) : Prop :=
  ∃ e, takeException cfg n s = some (.next e) ∧
    ∃ m u, Path cfg InHandler m e u ∧ u.sys.ipsr = 0 ∧ Q u

/-- The run of a schedule, followed by `tail` more instructions. -/
inductive IRun (cfg : Config) (tail : Nat) : List (Nat × Nat) → State → State → Prop
  | last {s t} : Path cfg Any tail s t → IRun cfg tail [] s t
  | exc {gap n sch s t e m u v} : Path cfg Any gap s t → takeException cfg n t = some (.next e) →
      Path cfg InHandler m e u → u.sys.ipsr = 0 → IRun cfg tail sch u v →
      IRun cfg tail ((gap, n) :: sch) s v

/-- A schedule has at most one run. -/
theorem IRun.det {cfg tail sch s t u} (h : IRun cfg tail sch s t) (h' : IRun cfg tail sch s u) :
    t = u := by
  induction h with
  | last a => cases h' with | last b => exact a.det b
  | exc a b c d _ ih =>
    cases h' with
    | exc a' b' c' d' e' =>
      cases a.det a'
      rw [b] at b'; cases b'
      have neg : ∀ x : State, InHandler x → ¬ x.sys.ipsr = 0 := fun _ h => h
      obtain ⟨-, e⟩ := Path.first_det (Q := fun x => x.sys.ipsr = 0) (c.mono neg) d (c'.mono neg) d'
      subst e
      exact ih e'

/-! ### The rule for a system -/

/-- The ghost state after a schedule. -/
def after {σ : Type} (next : σ → Nat → σ) : List (Nat × Nat) → σ → σ
  | [], g => g
  | e :: sch, g => after next sch (next g e.2)

/-- Every exception of the schedule comes in a ghost state that allows it. -/
def Allowed {σ : Type} (next : σ → Nat → σ) (ok : σ → Nat → Prop) : List (Nat × Nat) → σ → Prop
  | [], _ => True
  | e :: sch, g => ok g e.2 ∧ Allowed next ok sch (next g e.2)

/-- An invariant that every instruction keeps holds after any number of them. -/
theorem keep {cfg : Config} {I : State → Prop} (hI : ∀ s, I s → ∃ t, step cfg s = .next t ∧ I t) :
    ∀ n s, I s → ∃ t, Path cfg Any n s t ∧ I t := by
  intro n
  induction n with
  | zero => exact fun s h => ⟨s, rfl, h⟩
  | succ n ih =>
    intro s h
    obtain ⟨t, hs, ht⟩ := hI s h
    obtain ⟨u, h1, h2⟩ := ih t ht
    exact ⟨u, ⟨trivial, t, hs, h1⟩, h2⟩

theorem settled {cfg : Config} {I : State → Prop} {B n : Nat} {s : State}
    (hI : ∀ s, I s → ∃ t, step cfg s = .next t ∧ I t) (h : Within cfg Any B s I) (hn : B ≤ n) :
    ∃ t, Path cfg Any n s t ∧ I t := by
  obtain ⟨m, hm, t, h1, h2⟩ := h
  obtain ⟨u, h3, h4⟩ := keep hI (n - m) t h2
  exact ⟨u, by have := h1.trans h3; rwa [show m + (n - m) = n by omega] at this, h4⟩

/-- **Main loop and handlers together.** `g` is the ghost state, what has happened so far.
* `I g` is the invariant of the main loop. Every single instruction keeps it (`idle`).
* An exception `n` in a state with `I g` is handled and leads to `J (next g n)` (`irq`).
* From `J g` at most `B` instructions lead back to `I g` (`settle`).
Then every schedule whose gaps are at least `B` has a run, and `I` holds at its end. -/
theorem irun_of_contracts {cfg : Config} {σ : Type} (next : σ → Nat → σ) (ok : σ → Nat → Prop)
    (I J : σ → State → Prop) (B : Nat)
    (idle : ∀ g s, I g s → ∃ t, step cfg s = .next t ∧ I g t)
    (irq : ∀ g n s, ok g n → I g s → Handled cfg n s (J (next g n)))
    (settle : ∀ g s, J g s → Within cfg Any B s (I g))
    (tail : Nat) (ht : B ≤ tail) :
    ∀ sch g s, Allowed next ok sch g → (∀ e ∈ sch, B ≤ e.1) → Within cfg Any B s (I g) →
      ∃ t, IRun cfg tail sch s t ∧ I (after next sch g) t := by
  intro sch
  induction sch with
  | nil =>
    intro g s _ _ h
    obtain ⟨t, h1, h2⟩ := settled (idle g) h ht
    exact ⟨t, .last h1, h2⟩
  | cons e sch ih =>
    intro g s hok hg h
    obtain ⟨t, h1, h2⟩ := settled (idle g) h (hg e (.head _))
    obtain ⟨x, h3, m, u, h4, h5, h6⟩ := irq g e.2 t hok.1 h2
    obtain ⟨v, h7, h8⟩ := ih (next g e.2) u hok.2 (fun e he => hg e (.tail _ he)) (settle _ u h6)
    exact ⟨v, .exc h1 h3 h4 h5 h7, h8⟩

/-! ### The stacked xPSR -/

theorem xpsr_bit (s : State) (pad : Bool) (i : Nat) : (s.xpsr pad).getLsbD i =
    if i < 9 then (BitVec.ofNat 9 s.sys.ipsr).getLsbD i
    else if i - 9 < 1 then (BitVec.ofBool pad).getLsbD (i - 9)
    else if i - 9 - 1 < 6 then (s.it.extractLsb' 2 6).getLsbD (i - 9 - 1)
    else if i - 9 - 1 - 6 < 9 then (0b100000000#9).getLsbD (i - 9 - 1 - 6)
    else if i - 9 - 1 - 6 - 9 < 2 then (s.it.extractLsb' 0 2).getLsbD (i - 9 - 1 - 6 - 9)
    else if i - 9 - 1 - 6 - 9 - 2 < 1 then (BitVec.ofBool s.q).getLsbD (i - 9 - 1 - 6 - 9 - 2)
    else if i - 9 - 1 - 6 - 9 - 2 - 1 < 1 then (BitVec.ofBool s.f.v).getLsbD (i - 9 - 1 - 6 - 9 - 2 - 1)
    else if i - 9 - 1 - 6 - 9 - 2 - 1 - 1 < 1 then
      (BitVec.ofBool s.f.c).getLsbD (i - 9 - 1 - 6 - 9 - 2 - 1 - 1)
    else if i - 9 - 1 - 6 - 9 - 2 - 1 - 1 - 1 < 1 then
      (BitVec.ofBool s.f.z).getLsbD (i - 9 - 1 - 6 - 9 - 2 - 1 - 1 - 1)
    else (BitVec.ofBool s.f.n).getLsbD (i - 9 - 1 - 6 - 9 - 2 - 1 - 1 - 1 - 1) := by
  unfold State.xpsr
  change @BitVec.getLsbD (1 + 1 + 1 + 1 + 1 + 2 + 9 + 6 + 1 + 9) _ i = _
  simp only [BitVec.getLsbD_append]

theorem xpsr_flags (s : State) (pad : Bool) : flagsOf (s.xpsr pad) = s.f := by
  simp [flagsOf, xpsr_bit, -BitVec.getLsbD_eq_getElem]

theorem xpsr_q (s : State) (pad : Bool) : (s.xpsr pad).getLsbD 27 = s.q := by
  simp [xpsr_bit, -BitVec.getLsbD_eq_getElem]

theorem xpsr_t (s : State) (pad : Bool) : (s.xpsr pad).getLsbD 24 = true := by
  rw [xpsr_bit]; rfl

theorem xpsr_pad (s : State) (pad : Bool) : (s.xpsr pad).getLsbD 9 = pad := by
  simp [xpsr_bit, -BitVec.getLsbD_eq_getElem]

theorem xpsr_num (s : State) (pad : Bool) (h : s.sys.ipsr = 0) :
    ((s.xpsr pad).extractLsb' 0 9).toNat = 0 := by
  have : (s.xpsr pad).extractLsb' 0 9 = 0#9 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', xpsr_bit]
    simp [hi, h]
  rw [this]; rfl

theorem xpsr_it (s : State) (pad : Bool) :
    (s.xpsr pad).extractLsb' 10 6 ++ (s.xpsr pad).extractLsb' 25 2 = s.it := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', xpsr_bit, xpsr_bit]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [BitVec.getLsbD_extractLsb', -BitVec.getLsbD_eq_getElem]

/-! ### The rule for a handler -/

theorem or_four {x : Word} (h : x.getLsbD 2 = true) : (x - 4) ||| 4 = x := by
  have hb : x.toNat / 4 % 2 = 1 := by
    have : x.toNat.testBit 2 = true := h
    simpa [Nat.testBit_eq_decide_div_mod_eq] using this
  have hs : (x - 4).toNat = x.toNat - 4 := by
    rw [BitVec.toNat_sub, show (4 : Word).toNat = 4 from rfl]; have := x.isLt; omega
  have : (x - 4) &&& 4 = 0 := by
    have h2 : (x - 4).getLsbD 2 = false := by
      show (x - 4).toNat.testBit 2 = false
      rw [hs, Nat.testBit_eq_decide_div_mod_eq]; simp; omega
    rw [show (4 : Word) = BitVec.twoPow 32 2 from rfl] at h2 ⊢
    rw [BitVec.and_twoPow, h2]; rfl
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ this, BitVec.sub_add_cancel]

/-- Whether entry leaves one word below SP free, to align the frame. -/
def framePad (cfg : Config) (s : State) : Bool :=
  (cfg.stkAlign || cfg.profile == .v6m) && (s.r 13).getLsbD 2

theorem framePad_def (cfg : Config) (s : State) :
    ((cfg.stkAlign || cfg.profile == .v6m) && (s.r 13).getLsbD 2) = framePad cfg s := rfl

/-- Where entry puts the eight-word frame. -/
def frameAt (cfg : Config) (s : State) : Word := s.r 13 - (if framePad cfg s then 36 else 32)

/-- What a handler can rely on: `s` is the interrupted state, `e` the state at its first instruction. -/
structure Entered (n : Nat) (s : State) (fp vec : Word) (e : State) : Prop where
  pc : e.pc = vec &&& 0xFFFFFFFE#32
  it : e.it = 0
  sp : e.r 13 = fp
  lr : e.r 14 = 0xFFFFFFF9#32
  regs : ∀ j : Reg, j ≠ 13 → j ≠ 14 → e.r j = s.r j
  sys : e.sys = { s.sys with ipsr := n, active := [n] }
  mem : ∀ a : Word, 32 ≤ (a - fp).toNat → e.mem a = s.mem a
  trace : e.trace = s.trace ++ [.exc n]
  dev : e.dev = s.dev
  reads : e.reads = s.reads

/-- What a handler has to keep: `v` is the state before its return instruction. -/
structure Leaving (cfg : Config) (e v : State) : Prop where
  ret : step cfg v = exceptionReturn cfg 0xFFFFFFF9#32 v
  sp : v.r 13 = e.r 13
  regs : ∀ j : Reg, 4 ≤ j.val → j ≠ 12 → j ≠ 13 → j ≠ 14 → v.r j = e.r j
  sys : v.sys = e.sys
  frame : ∀ a : Word, (a - e.r 13).toNat < 32 → v.mem a = e.mem a
  dev : v.dev = e.dev

/-- The interrupted program goes on where it was: registers, flags, ITSTATE and system state are as
before. Only memory, trace and the read count can differ. -/
structure Resumed (s u : State) : Prop where
  r : u.r = s.r
  pc : u.pc = s.pc
  f : u.f = s.f
  q : u.q = s.q
  it : u.it = s.it
  sys : u.sys = s.sys
  dev : u.dev = s.dev

/-- The conditions under which exception `n` can interrupt Thread mode on the main stack. -/
structure Ready (cfg : Config) (n : Nat) (vec : Word) (x : Bool) (s : State) : Prop where
  num : n ≠ 0
  thread : s.sys.ipsr = 0
  active : s.sys.active = []
  spsel : s.sys.spsel = false
  faultmask : s.sys.faultmask = false
  take : canTake cfg n s = true
  align : (s.r 13).toNat % 4 = 0
  pc : s.pc.getLsbD 0 = false
  stack : ∀ i < 8, cfg.kindAt (frameAt cfg s + BitVec.ofNat 32 (4 * i)) 4 = some (.ram x)
  vecKind : cfg.kindAt (s.sys.vtor + BitVec.ofNat 32 (4 * n)) 4 = some .rom
  vecAlign : (s.sys.vtor + BitVec.ofNat 32 (4 * n)).toNat % 4 = 0
  vec : cfg.rom.read .w (s.sys.vtor + BitVec.ofNat 32 (4 * n)) = vec
  thumb : (cfg.rom.read .w (s.sys.vtor + BitVec.ofNat 32 (4 * n))).getLsbD 0 = true

theorem Mem.write_ne {m : Mem} {a v x : Word} (h : 4 ≤ (x - a).toNat) : Mem.write m .w a v x = m x :=
  write_frame m .w a v x h

theorem framePad_sp {cfg : Config} {s : State} :
    (frameAt cfg s + 32) ||| (if framePad cfg s then 4 else 0) = s.r 13 := by
  unfold frameAt
  by_cases h : framePad cfg s = true
  · have hb : (s.r 13).getLsbD 2 = true := by
      simp only [framePad, Bool.and_eq_true] at h; exact h.2
    rw [h, ite_eq_left rfl, ite_eq_left rfl]
    have : s.r 13 - 36 + 32 = s.r 13 - 4 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub]
      have := (s.r 13).isLt
      simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat]; omega
    rw [this, or_four hb]
  · rw [ite_eq_right h, ite_eq_right h, BitVec.sub_add_cancel]; exact BitVec.or_zero

theorem word_align {a : Word} (h : a.toNat % 4 = 0) (i : Nat) :
    (a + BitVec.ofNat 32 (4 * i)).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Memory with the eight words `w` from `fp` on. -/
def frameMem (m : Mem) (fp : Word) (w : Fin 8 → Word) : Mem :=
  Mem.write (Mem.write (Mem.write (Mem.write (Mem.write (Mem.write (Mem.write (Mem.write m
    .w fp (w 0)) .w (fp + 4#32) (w 1)) .w (fp + 8#32) (w 2)) .w (fp + 12#32) (w 3))
    .w (fp + 16#32) (w 4)) .w (fp + 20#32) (w 5)) .w (fp + 24#32) (w 6)) .w (fp + 28#32) (w 7)

/-- The eight words of the frame and the state they are pushed from. -/
theorem push_frame {cfg : Config} {s : State} {x : Bool} {fp : Word} (w : Fin 8 → Word)
    (hk : ∀ i < 8, cfg.kindAt (fp + BitVec.ofNat 32 (4 * i)) 4 = some (.ram x))
    (ha : fp.toNat % 4 = 0) : ∃ m : Mem,
      s.storeWords cfg fp [w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7] = .ok { s with mem := m } ∧
      (∀ i : Fin 8, m.read .w (fp + BitVec.ofNat 32 (4 * i.val)) = w i) ∧
      ∀ a : Word, 32 ≤ (a - fp).toNat → m a = s.mem a := by
  have st : ∀ (i : Nat), i < 8 → ∀ (t : State) (v : Word), t.store cfg true .w (fp + BitVec.ofNat 32 (4 * i)) v =
      .ok { t with mem := Mem.write t.mem .w (fp + BitVec.ofNat 32 (4 * i)) v } := fun i hi t v =>
    store_ram (hk i hi) fun _ => word_align ha i
  have s0 := st 0 (by decide); have s1 := st 1 (by decide); have s2 := st 2 (by decide)
  have s3 := st 3 (by decide); have s4 := st 4 (by decide); have s5 := st 5 (by decide)
  have s6 := st 6 (by decide); have s7 := st 7 (by decide)
  simp only [Nat.reduceMul, BitVec.add_zero] at s0 s1 s2 s3 s4 s5 s6 s7
  refine ⟨frameMem s.mem fp w, ?_, ?_, ?_⟩
  · simp only [State.storeWords, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd,
      s0, s1, s2, s3, s4, s5, s6, s7]
    rfl
  · intro i
    rcases i with ⟨i, hi⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) [frameMem, read_write_off, read_write_off0', Size.trunc]
  · intro a h
    have f : ∀ i ≤ 28, 4 ≤ (a - (fp + BitVec.ofNat 32 i)).toNat := by
      intro i hi
      rw [BitVec.toNat_sub] at h ⊢
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := a.isLt; have := fp.isLt; omega
    have f0 := f 0 (by decide)
    simp only [BitVec.add_zero] at f0
    simp only [frameMem, Mem.write_ne, f0, f 4 (by decide), f 8 (by decide), f 12 (by decide), f 16 (by decide),
      f 20 (by decide), f 24 (by decide), f 28 (by decide)]

theorem enter_eq (cfg : Config) (n : Nat) (s : State) : enterException cfg n s =
    match s.storeWords cfg (frameAt cfg s)
        [s.r 0, s.r 1, s.r 2, s.r 3, s.r 12, s.r 14, s.pc, s.xpsr (framePad cfg s)] with
    | .error k => .fault k
    | .ok t =>
      match t.load cfg true .w (s.sys.vtor + BitVec.ofNat 32 (4 * n)) with
      | .error k => .fault k
      | .ok (vec, t) =>
        if vec.getLsbD 0 = false then .fault .invalidState else
        .next { t with
          r := upd (upd t.r 14 (if s.sys.ipsr ≠ 0 then 0xFFFFFFF1#32
            else if s.sys.spsel then 0xFFFFFFFD#32 else 0xFFFFFFF9#32)) 13
              (if s.sys.spsel then s.sys.spOther else frameAt cfg s)
          pc := vec &&& 0xFFFFFFFE#32
          it := 0
          excl := none
          trace := t.trace ++ [.exc n]
          sys := { t.sys with
            ipsr := n, active := n :: s.sys.active, spsel := false
            spOther := if s.sys.spsel then frameAt cfg s else s.sys.spOther } } := rfl

/-- Exception entry from Thread mode. The frame holds the interrupted context. -/
theorem entry {cfg : Config} {n : Nat} {vec : Word} {x : Bool} {s : State} (h : Ready cfg n vec x s) :
    ∃ e, takeException cfg n s = some (.next e) ∧ Entered n s (frameAt cfg s) vec e ∧
      ∀ i : Fin 8, e.mem.read .w (frameAt cfg s + BitVec.ofNat 32 (4 * i.val)) =
        #[s.r 0, s.r 1, s.r 2, s.r 3, s.r 12, s.r 14, s.pc, s.xpsr (framePad cfg s)][i] := by
  have ha : (frameAt cfg s).toNat % 4 = 0 := by
    have := h.align; have := (s.r 13).isLt
    unfold frameAt; split <;> rw [BitVec.toNat_sub] <;> simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat] <;> omega
  obtain ⟨m, h1, h2, h3⟩ := push_frame (s := s)
    (fun i => #[s.r 0, s.r 1, s.r 2, s.r 3, s.r 12, s.r 14, s.pc, s.xpsr (framePad cfg s)][i]) h.stack ha
  have hv : State.load cfg { s with mem := m } true .w (s.sys.vtor + BitVec.ofNat 32 (4 * n)) =
      .ok (vec, { s with mem := m }) := by rw [load_rom h.vecKind fun _ => h.vecAlign, h.vec]
  refine ⟨{ s with
      r := upd (upd s.r 14 0xFFFFFFF9#32) 13 (frameAt cfg s), pc := vec &&& 0xFFFFFFFE#32, it := 0
      mem := m, excl := none, trace := s.trace ++ [.exc n], sys := { s.sys with ipsr := n, active := [n] } },
    ?_, ⟨rfl, rfl, by simp, by simp, ?_, rfl, h3, rfl, rfl, rfl⟩, h2⟩
  · rw [takeException, ite_eq_left h.take]
    congr 1
    have h1 : s.storeWords cfg (frameAt cfg s)
        [s.r 0, s.r 1, s.r 2, s.r 3, s.r 12, s.r 14, s.pc, s.xpsr (framePad cfg s)] =
        .ok { s with mem := m } := h1
    rw [enter_eq, h1]
    have ht := h.thumb
    rw [h.vec] at ht
    simp only [hv, ht, h.thread, h.spsel, h.active]
    simp
  · intro j h13 h14; simp [h13, h14]

/-- Exception return to Thread mode, from the frame that `entry` made. -/
theorem return_ {cfg : Config} {n : Nat} {vec : Word} {x : Bool} {s e v : State} (h : Ready cfg n vec x s)
    (he : Entered n s (frameAt cfg s) vec e)
    (hf : ∀ i : Fin 8, e.mem.read .w (frameAt cfg s + BitVec.ofNat 32 (4 * i.val)) =
        #[s.r 0, s.r 1, s.r 2, s.r 3, s.r 12, s.r 14, s.pc, s.xpsr (framePad cfg s)][i])
    (hv : Leaving cfg e v) : ∃ u, step cfg v = .next u ∧ Resumed s u ∧
      u.mem = v.mem ∧ u.trace = v.trace ∧ u.reads = v.reads := by
  have ha : (frameAt cfg s).toNat % 4 = 0 := by
    have := h.align; have := (s.r 13).isLt
    unfold frameAt; split <;> rw [BitVec.toNat_sub] <;> simp only [BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat] <;> omega
  have hstack := h.stack
  have hq := framePad_sp (cfg := cfg) (s := s)
  generalize hfp : frameAt cfg s = fp at *
  have hg : ∀ i : Fin 8, v.mem.read .w (fp + BitVec.ofNat 32 (4 * i.val)) =
      #[s.r 0, s.r 1, s.r 2, s.r 3, s.r 12, s.r 14, s.pc, s.xpsr (framePad cfg s)][i] := by
    intro i
    rw [← hf i]
    apply read_congr
    intro j hj
    apply hv.frame
    rw [he.sp, BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := i.isLt; simp only [Size.bytes] at hj; omega
  have ld : ∀ (i : Fin 8) (t : State), t.mem = v.mem →
      t.load cfg true .w (fp + BitVec.ofNat 32 (4 * i.val)) =
      .ok (#[s.r 0, s.r 1, s.r 2, s.r 3, s.r 12, s.r 14, s.pc, s.xpsr (framePad cfg s)][i], t) := by
    intro i t ht
    rw [load_ram (hstack i i.isLt) fun _ => word_align ha i, ht, hg]
  have l0 : ∀ t : State, t.mem = v.mem → t.load cfg true .w fp = .ok (s.r 0, t) := by simpa using ld 0
  have l1 : ∀ t : State, t.mem = v.mem → t.load cfg true .w (fp + 4#32) = .ok (s.r 1, t) := ld 1
  have l2 : ∀ t : State, t.mem = v.mem → t.load cfg true .w (fp + 8#32) = .ok (s.r 2, t) := ld 2
  have l3 : ∀ t : State, t.mem = v.mem → t.load cfg true .w (fp + 12#32) = .ok (s.r 3, t) := ld 3
  have l4 : ∀ t : State, t.mem = v.mem → t.load cfg true .w (fp + 16#32) = .ok (s.r 12, t) := ld 4
  have l5 : ∀ t : State, t.mem = v.mem → t.load cfg true .w (fp + 20#32) = .ok (s.r 14, t) := ld 5
  have l6 : ∀ t : State, t.mem = v.mem → t.load cfg true .w (fp + 24#32) = .ok (s.pc, t) := ld 6
  have l7 : ∀ t : State, t.mem = v.mem →
      t.load cfg true .w (fp + 28#32) = .ok (s.xpsr (framePad cfg s), t) := ld 7
  have hr : (s.xpsr (framePad cfg s)).extractLsb' 0 9 = 0#9 :=
    BitVec.eq_of_toNat_eq (xpsr_num s _ h.thread)
  have hc : ((cfg.stkAlign || cfg.profile == .v6m) && framePad cfg s) = framePad cfg s := by
    simp only [framePad]; cases (cfg.stkAlign || cfg.profile == .v6m) <;> simp
  have hsys := hv.sys
  rw [he.sys] at hsys
  have hsp : v.r 13 = fp := hv.sp.trans he.sp
  have hsy : s.sys = { s.sys with ipsr := 0, active := [], spsel := false, faultmask := false } := by
    have h1 := h.thread; have h2 := h.active; have h3 := h.spsel; have h4 := h.faultmask
    cases hh : s.sys; simp_all
  refine ⟨{ v with
      r := upd (upd (upd (upd (upd (upd (upd v.r 0 (s.r 0)) 1 (s.r 1)) 2 (s.r 2)) 3 (s.r 3))
        12 (s.r 12)) 14 (s.r 14)) 13 (s.r 13)
      pc := s.pc, f := s.f, q := s.q, it := s.it, excl := none, sys := s.sys }, ?_,
    ⟨?_, rfl, rfl, rfl, rfl, rfl, hv.dev.trans he.dev⟩, rfl, rfl, rfl⟩
  · rw [hv.ret]
    unfold exceptionReturn
    simp only [BitVec.ofNat_eq_ofNat] at hq
    simp [-BitVec.getLsbD_eq_getElem, -Bool.and_eq_true, -Bool.or_eq_true, hsys, hsp, State.loadRegs, BitVec.add_assoc, l0, l1, l2, l3, l4, l5, l6, l7, h.pc, xpsr_t,
      hr, xpsr_pad, hc, xpsr_q, xpsr_flags, xpsr_it, hq, h.faultmask]
    conv => rhs; rw [hsy]
  · funext j
    by_cases h13 : j = 13
    · simp [h13]
    by_cases h14 : j = 14
    · simp [h14]
    by_cases h12 : j = 12
    · simp [h12]
    by_cases h4 : 4 ≤ j.val
    · have : v.r j = s.r j := (hv.regs j h4 h12 h13 h14).trans (he.regs j h13 h14)
      have h0 : j ≠ 0 := by rintro rfl; exact absurd h4 (by decide)
      have h1 : j ≠ 1 := by rintro rfl; exact absurd h4 (by decide)
      have h2 : j ≠ 2 := by rintro rfl; exact absurd h4 (by decide)
      have h3 : j ≠ 3 := by rintro rfl; exact absurd h4 (by decide)
      simp [h0, h1, h2, h3, h12, h13, h14, this]
    · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
        rcases j with ⟨j, hj⟩; simp only [Fin.ext_iff] at *; omega
      rcases this with rfl | rfl | rfl | rfl <;> simp

/-- **Handler rule.** Take the contract of the handler's code (`body`): from every state in which it
can be entered it runs, stays in Handler mode, keeps what `Leaving` lists, and has the effect `E` on
memory, trace and read count. Then the exception as a whole resumes the interrupted program with
only that effect. -/
theorem handled {cfg : Config} {n N : Nat} {vec : Word} {x : Bool} {s : State}
    {E : Mem → List Ev → Nat → Prop} (h : Ready cfg n vec x s)
    (body : ∀ e, Entered n s (frameAt cfg s) vec e →
      Within cfg InHandler N e fun v => Leaving cfg e v ∧ E v.mem v.trace v.reads) :
    Handled cfg n s fun u => Resumed s u ∧ E u.mem u.trace u.reads := by
  obtain ⟨e, h1, h2, h3⟩ := entry h
  obtain ⟨m, -, v, h4, h5, h6⟩ := body e h2
  obtain ⟨u, h7, h8, h9, h10, h11⟩ := return_ h h2 h3 h5
  have hin : InHandler v := by
    unfold InHandler; rw [h5.sys, h2.sys]; exact h.num
  refine ⟨e, h1, m + 1, u, h4.trans ⟨hin, u, h7, rfl⟩, ?_, h8, ?_⟩
  · rw [h8.sys]; exact h.thread
  · rwa [h9, h10, h11]

end CortexM.Machine
