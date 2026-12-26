import systick.Code
import CortexM.Embedded.Interrupt
/-!
The LED blinks by the SysTick interrupt, from reset, under every schedule of the interrupt.

The program sets up the timer and port B, and then its main loop polls the counter `s_ticks` that
the interrupt handler counts up. Every 500 ticks it writes the pin. The theorem at the end takes any
sequence of SysTick exceptions, each at any instruction boundary (also inside an IT block) that is at
least 29 instructions after the last handler returned, and gives the exact order of all peripheral
writes and exception entries, and the counter.

The proof has these parts, which only meet through their contracts:
* `start`, `arm`, `modes`, `first`: startup code, setup and the first turn of the main loop,
* `Idle`: the invariant of the main loop at every instruction, `idle_step`,
* `handler`: the contract of `SysTick_Handler`, `exception`: the effect on the interrupted loop,
* `fire`: the turn that writes the pin, `settle`: after a tick the invariant is back,
* `systick`: `irun_of_contracts` puts them together.
-/
namespace Systick
open CortexM.Machine

/-- What the peripherals return: `d n a` is the value of read number `n` when it is at address `a`. -/
abbrev Dev := Nat → Word → Word

/-- The write that turns SysTick and its interrupt on. -/
def enable : Ev := .write 4 0xE000E010#32 7#32

/-- The writes of the setup: port B clock, SysTick reload value and counter, SysTick on, SYSCFG clock,
mode of pin 7 cleared, mode of pin 7 set to output. -/
def setup (d : Dev) : List Ev :=
  [.write 4 0x40023830#32 (d 0 0x40023830#32 ||| 0x2#32), .write 4 0xE000E014#32 15999#32,
   .write 4 0xE000E018#32 0#32, enable, .write 4 0x40023844#32 (d 1 0x40023844#32 ||| 0x4000#32),
   .write 4 0x40020400#32 (d 2 0x40020400#32 &&& ~~~0xC000#32),
   .write 4 0x40020400#32 (d 3 0x40020400#32 ||| 0x4000#32)]

/-- What tick `n + 1` adds: the exception entry and, if it completes a period of 500 ticks, a write
to the pin. It goes low after the first period, high after the second, and so on. -/
def tick (n : Nat) : List Ev :=
  if (n + 1) % 500 = 0 then
    [.exc 15, .write 4 0x40020418#32 (if (n + 1) / 500 % 2 = 1 then 0x800000#32 else 0x80#32)]
  else [.exc 15]

/-- Everything that is observed up to tick `n`. -/
def events (d : Dev) : Nat → List Ev
  | 0 => setup d
  | n + 1 => events d n ++ tick n

variable {flash : Mem} {d : Dev} {n m t on j : Nat} {o : Word} {tr : List Ev} {s : State}

/-- The board with an ARMv7-M core. -/
abbrev cfg (flash : Mem) : Config := stm32f4 .v7m flash

/-! ### Startup and setup -/

/-- What the startup and setup blocks hand on. `o` is the stack pointer that is not in use. -/
structure At (d : Dev) (o pc sp : Word) (reads : Nat) (tr : List Ev) (s : State) : Prop where
  pc : s.pc = pc
  it : s.it = 0
  sp : s.r 13 = sp
  sys : s.sys = { spOther := o }
  dev : s.dev = d
  reads : s.reads = reads
  trace : s.trace = tr

/-- `.bss` is clear: `on` at 0x20000000 and `s_ticks` at 0x20000004. -/
def Clear (s : State) : Prop :=
  s.mem.read .b 0x20000000#32 = 0#32 ∧ s.mem.read .w 0x20000004#32 = 0#32

section
variable (h : Holds flash image)
include h

theorem start (hs : At d o 0x08000268#32 0x20030000#32 0 [] s) :
    Within (cfg flash) Any 24 s fun t => At d o 0x080001cc#32 0x2002FFF8#32 0 [] t ∧ Clear t := by
  obtain ⟨hpc, hit, hsp, hy, hd, hr, ht⟩ := hs
  istep (i268 h) [hsp, hpc]
  istep (i26a h) []
  istep (i26c h) []
  istep (i270 h) []
  istep (i274 h) []
  istep (i278 h) []
  istep (i27c h) []
  istep (i27e h) [Cond.holds, subFlags]
  istep (i280 h) []
  istep (i282 h) []
  istep (i284 h) []
  istep (i288 h) []
  istep (i28a h) [Cond.holds, subFlags]
  istep (i284 h) []
  istep (i288 h) []
  istep (i28a h) [Cond.holds, subFlags]
  istep (i28c h) []
  istep (i290 h) []
  istep (i294 h) []
  istep (i298 h) []
  istep (i29c h) []
  istep (i29e h) [Cond.holds, subFlags]
  istep (i2b4 h) []
  refine .done ⟨⟨rfl, hit, by simp, hy, hd, hr, ht⟩, ?_, by simp [Size.trunc]⟩
  simp [Mem.read, Mem.write]

/-- State at the instruction that turns SysTick on. -/
theorem arm (hs : At d o 0x080001cc#32 0x2002FFF8#32 0 [] s ∧ Clear s) :
    Within (cfg flash) Any 12 s fun t =>
      (At d o 0x080001f0#32 0x2002FFF8#32 1 ((setup d).take 3) t ∧ Clear t) ∧
      t.r 0 = 0x40023830#32 ∧ t.r 1 = 0#32 ∧ t.r 2 = 0xE000E010#32 ∧ t.r 3 = 7#32 := by
  obtain ⟨⟨hpc, hit, hsp, hy, hd, hr, ht⟩, hm⟩ := hs
  istep (i1cc h) [hpc]
  istep (i1d0 h) []
  istep (i1d4 h) [hd, hr]
  istep (i1d6 h) []
  istep (i1da h) []
  istep (i1de h) []
  istep (i1e0 h) []
  istep (i1e4 h) []
  istep (i1e8 h) []
  istep (i1ea h) []
  istep (i1ec h) []
  istep (i1ee h) []
  exact .done ⟨⟨⟨rfl, hit, by simp [hsp], hy, rfl, rfl, by simp [setup, ht]⟩, hm⟩,
    by simp, by simp, by simp, by simp⟩

/-- The write that turns SysTick on. -/
theorem turn_on (hs : (At d o 0x080001f0#32 0x2002FFF8#32 1 ((setup d).take 3) s ∧ Clear s) ∧
      s.r 0 = 0x40023830#32 ∧ s.r 1 = 0#32 ∧ s.r 2 = 0xE000E010#32 ∧ s.r 3 = 7#32) :
    ∃ t, step (cfg flash) s = .next t ∧
      (At d o 0x080001f2#32 0x2002FFF8#32 1 ((setup d).take 4) t ∧ Clear t) ∧
      t.r 0 = 0x40023830#32 ∧ t.r 1 = 0#32 := by
  obtain ⟨⟨⟨hpc, hit, hsp, hy, hd, hr, ht⟩, hm⟩, h0, h1, h2, h3⟩ := hs
  apply Result.of_andThen
  xstep (i1f0 h) [h2, h3, hpc]
  exact ⟨⟨⟨rfl, hit, hsp, hy, hd, hr, by simp [setup, enable, ht]⟩, hm⟩, h0, h1⟩

end

/-! ### The main loop -/

/-- State of the main loop. `n` is the tick counter, `t` the expiration time of the software timer
in R1, `on` the next level of the pin in R3, `tr` the trace. -/
structure Loop (o : Word) (tr : List Ev) (n t on : Nat) (s : State) : Prop where
  r0 : s.r 0 = 0x20000004#32
  r1 : s.r 1 = BitVec.ofNat 32 t
  r3 : s.r 3 = BitVec.ofNat 32 on
  r12 : s.r 12 = 0x40020400#32
  sp : s.r 13 = 0x2002FFF8#32
  r14 : s.r 14 = 0x20000000#32
  sys : s.sys = { spOther := o }
  ticks : s.mem.read .w 0x20000004#32 = BitVec.ofNat 32 n
  trace : s.trace = tr

/-- The eight places of a turn that finds nothing to do. `m` is the counter value that the turn has
loaded. Place 5 is inside an IT block. -/
def Phase (m t : Nat) : Nat → State → Prop
  | 0, s => s.pc = 0x08000230#32 ∧ s.it = 0
  | 1, s => s.pc = 0x08000232#32 ∧ s.it = 0 ∧ s.r 4 = BitVec.ofNat 32 m
  | 2, s => s.pc = 0x08000234#32 ∧ s.it = 0 ∧ s.r 4 = BitVec.ofNat 32 m ∧ s.r 5 = BitVec.ofNat 32 t - 1#32
  | 3, s => s.pc = 0x08000238#32 ∧ s.it = 0 ∧ s.r 4 = BitVec.ofNat 32 m ∧ s.r 5 = BitVec.ofNat 32 t - 1#32 ∧
      s.r 2 = BitVec.ofNat 32 m + 500#32
  | 4, s => s.pc = 0x0800023a#32 ∧ s.it = 0 ∧ s.r 4 = BitVec.ofNat 32 m ∧ s.f.c = false
  | 5, s => s.pc = 0x0800023c#32 ∧ s.it = 0x28#8 ∧ s.r 4 = BitVec.ofNat 32 m ∧ s.f.c = false
  | 6, s => s.pc = 0x0800023e#32 ∧ s.it = 0 ∧ s.r 4 = BitVec.ofNat 32 m
  | 7, s => s.pc = 0x08000240#32 ∧ s.it = 0 ∧ s.f.c = false
  | _, _ => False

/-- The timer has not expired at tick `m`, and its time is in the period that starts there. -/
def Waiting (m t : Nat) : Prop := m < t ∧ t ≤ m + 500 ∧ m + 1000 < 2 ^ 32

theorem Waiting.lt (hw : Waiting m t) : BitVec.ofNat 32 m < BitVec.ofNat 32 t := by
  obtain ⟨h1, h2, h3⟩ := hw
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem Waiting.early (hw : Waiting m t) :
    BitVec.ofNat 32 t - 1#32 < BitVec.ofNat 32 m + 500#32 := by
  obtain ⟨h1, h2, h3⟩ := hw
  rw [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

section
variable (h : Holds flash image)
include h

/-- The first place loads the counter. -/
theorem load_ticks (hs : Loop o tr n t on s) (hp : Phase m t 0 s) :
    ∃ u, step (cfg flash) s = .next u ∧ Loop o tr n t on u ∧ Phase n t 1 u := by
  obtain ⟨h0, h1, h3, h12, hsp, h14, hy, hm, ht⟩ := hs
  obtain ⟨hpc, hit⟩ := hp
  apply Result.of_andThen
  xstep (i230 h) [h0, hm, hpc]
  exact ⟨⟨by simp [h0], by simp [h1], by simp [h3], by simp [h12], by simp [hsp], by simp [h14], hy, hm, ht⟩,
    rfl, hit, by simp⟩

/-- The other places use the loaded value only, so the counter can have moved on. -/
theorem next_place (hw : Waiting m t) (hs : Loop o tr n t on s) (hj : 1 ≤ j) (hp : Phase m t j s) :
    ∃ u, step (cfg flash) s = .next u ∧ Loop o tr n t on u ∧ Phase m t (if j = 7 then 0 else j + 1) u := by
  obtain ⟨h0, h1, h3, h12, hsp, h14, hy, hm, ht⟩ := hs
  have hlt := hw.lt
  have hle := hw.early
  apply Result.of_andThen
  match j, hp with
  | 1, ⟨hpc, hit, h4⟩ =>
    xstep (i232 h) [h1, hpc]
    exact ⟨⟨by simp [h0], by simp [h1], by simp [h3], by simp [h12], by simp [hsp], by simp [h14], hy, hm, ht⟩,
      rfl, hit, by simp [h4], by simp⟩
  | 2, ⟨hpc, hit, h4, h5⟩ =>
    xstep (i234 h) [h4, hpc]
    exact ⟨⟨by simp [h0], by simp [h1], by simp [h3], by simp [h12], by simp [hsp], by simp [h14], hy, hm, ht⟩,
      rfl, hit, by simp [h4], by simp [h5], by simp⟩
  | 3, ⟨hpc, hit, h4, h5, h2⟩ =>
    xstep (i238 h) [h5, h2, hpc]
    exact ⟨⟨h0, h1, h3, h12, hsp, h14, hy, hm, ht⟩, rfl, hit, h4, by simpa [subFlags] using hle⟩
  | 4, ⟨hpc, hit, h4, hc⟩ =>
    xstep (i23a h) [hpc]
    exact ⟨⟨h0, h1, h3, h12, hsp, h14, hy, hm, ht⟩, rfl, rfl, h4, hc⟩
  | 5, ⟨hpc, hit, h4, hc⟩ =>
    xitstep (i23c h) [hpc, hit, hc, Cond.holds]
    exact ⟨⟨h0, h1, h3, h12, hsp, h14, hy, hm, ht⟩, rfl, rfl, h4⟩
  | 6, ⟨hpc, hit, h4⟩ =>
    xstep (i23e h) [hpc, h4, h1]
    exact ⟨⟨h0, h1, h3, h12, hsp, h14, hy, hm, ht⟩, rfl, hit, by simpa [subFlags] using hlt⟩
  | 7, ⟨hpc, hit, hc⟩ =>
    xstep (i240 h) [hpc, hc, Cond.holds]
    exact ⟨⟨h0, h1, h3, h12, hsp, h14, hy, hm, ht⟩, rfl, hit⟩

/-- From any place the turn ends at the top of the loop, with the same loop state. -/
theorem finish (hw : Waiting m t) : ∀ k j s, j + k = 8 → Loop o tr n t on s → Phase m t j s →
    Within (cfg flash) Any 8 s fun u => Loop o tr n t on u ∧ Phase m t 0 u := by
  have aux : ∀ k j s, 1 ≤ j → j + k = 8 → Loop o tr n t on s → Phase m t j s →
      Within (cfg flash) Any k s fun u => Loop o tr n t on u ∧ Phase m t 0 u := by
    intro k
    induction k with
    | zero => intro j s _ hk _ hp; cases hk; exact hp.elim
    | succ k ih =>
      intro j s hj hk hs hp
      obtain ⟨u, h1, h2, h3⟩ := next_place h hw hs hj hp
      refine Within.next trivial ?_
      rw [h1]
      split at h3
      · exact .done ⟨h2, h3⟩
      · exact ih (j + 1) u (by omega) (by omega) h2 h3
  intro k j s hk hs hp
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact .done ⟨hs, hp⟩
  · exact (aux k j s hj hk hs hp).mono (by omega) (fun _ => id) (fun _ => id)

/-- The rest of the setup, up to the top of the main loop. -/
theorem modes (hs : (At d o 0x080001f2#32 0x2002FFF8#32 1 ((setup d).take 4) s ∧ Clear s) ∧
      s.r 0 = 0x40023830#32 ∧ s.r 1 = 0#32) :
    Within (cfg flash) Any 17 s fun t => Loop o (setup d) 0 0 0 t ∧ Phase 0 0 0 t := by
  obtain ⟨⟨⟨hpc, hit, hsp, hy, hd, hr, ht⟩, hb, hm⟩, h0, h1⟩ := hs
  istep (i1f2 h) [h0, hd, hr, hpc]
  istep (i1f4 h) []
  istep (i1f8 h) []
  istep (i1fc h) []
  istep (i200 h) [h0]
  istep (i202 h) []
  istep (i206 h) []
  istep (i20a h) []
  istep (i20e h) []
  istep (i212 h) []
  istep (i216 h) []
  istep (i21a h) []
  istep (i21e h) []
  istep (i222 h) [hb]
  istep (i226 h) []
  istep (i22a h) []
  istep (i22e h) []
  exact .done ⟨⟨by simp, by simp [h1], by simp, by simp, by simp [hsp], by simp, hy, hm,
    by simp [setup, ht]⟩, rfl, hit⟩

/-- The first turn sets the timer to one period from now. -/
theorem first (hs : Loop o tr 0 0 0 s ∧ Phase 0 0 0 s) :
    Within (cfg flash) Any 9 s fun t => Loop o tr 0 500 0 t ∧ Phase 0 500 0 t := by
  obtain ⟨⟨h0, h1, h3, h12, hsp, h14, hy, hm, ht⟩, hpc, hit⟩ := hs
  istep (i230 h) [h0, hm, hpc]
  istep (i232 h) [h1]
  istep (i234 h) []
  istep (i238 h) []
  istep (i23a h) []
  itstep (i23c h) [Cond.holds, subFlags]
  istep (i23e h) []
  istep (i240 h) [Cond.holds, subFlags]
  exact .done ⟨⟨by simp [h0], by simp, by simp [h3], by simp [h12], by simp [hsp], by simp [h14],
    hy, hm, ht⟩, rfl, rfl⟩

/-- A turn at the expiration time: the pin is written, its next level flips, and the timer goes one
period on. -/
theorem fire (ht0 : 0 < t) (ht1 : t + 1000 < 2 ^ 32) (hon : on = 0 ∨ on = 1)
    (hs : Loop o tr t t on s ∧ s.pc = 0x08000230#32 ∧ s.it = 0) :
    Within (cfg flash) Any 21 s fun u =>
      Loop o (tr ++ [.write 4 0x40020418#32 (if on = 0 then 0x800000#32 else 0x80#32)]) t (t + 500) (1 - on) u ∧
      Phase t (t + 500) 0 u := by
  obtain ⟨⟨h0, h1, h3, h12, hsp, h14, hy, hm, ht⟩, hpc, hit⟩ := hs
  istep (i230 h) [h0, hm, hpc]
  have hc : BitVec.ofNat 32 t - 1#32 < BitVec.ofNat 32 t + 500#32 := by
    rw [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hn : ¬ BitVec.ofNat 32 t + 500#32 ≤ BitVec.ofNat 32 t - 1#32 := BitVec.not_le.mpr hc
  have h5 : BitVec.ofNat 32 (t + 500) = BitVec.ofNat 32 t + 500#32 := BitVec.ofNat_add t 500
  istep (i232 h) [h1]
  istep (i234 h) []
  istep (i238 h) []
  istep (i23a h) []
  itstep (i23c h) [Cond.holds, subFlags, hn]
  istep (i23e h) [h1]
  istep (i240 h) [Cond.holds, subFlags]
  istep (i242 h) [h1]
  istep (i244 h) []
  istep (i248 h) []
  itstep (i24a h) [Cond.holds, subFlags, h1]
  istep (i24e h) []
  istep (i250 h) [h3]
  istep (i252 h) []
  rcases hon with rfl | rfl
  · itstep (i254 h) [Cond.holds, subFlags]
    istep (i258 h) [h3]
    istep (i25c h) [h12]
    istep (i260 h) [h14]
    istep (i264 h) []
    istep (i266 h) [Cond.holds]
    exact .done ⟨⟨by simp [h0], by simp [h5], by simp, by simp [h12], by simp [hsp], by simp [h14],
      hy, by simp (disch := decide) [read_write_disj, hm], by simp [ht]⟩, rfl, rfl⟩
  · itstep (i254 h) [Cond.holds, subFlags]
    istep (i258 h) [h3]
    istep (i25c h) [h12]
    istep (i260 h) [h14]
    istep (i264 h) []
    istep (i266 h) [Cond.holds]
    exact .done ⟨⟨by simp [h0], by simp [h5], by simp, by simp [h12], by simp [hsp], by simp [h14],
      hy, by simp (disch := decide) [read_write_disj, hm], by simp [ht]⟩, rfl, rfl⟩

/-! ### The interrupt handler -/

/-- `SysTick_Handler` counts the word at 0x20000004 up and changes nothing else that matters. -/
theorem handler {fp : Word} {e : State} (hfp : fp = 0x2002FFD8#32)
    (hs : Loop o tr n t on s) (he : Entered 15 s fp 0x080001bd#32 e) :
    Within (cfg flash) InHandler 5 e fun v => Leaving (cfg flash) e v ∧
      v.mem.read .w 0x20000004#32 = BitVec.ofNat 32 (n + 1) ∧ v.trace = tr ++ [.exc 15] := by
  subst hfp
  have hi : e.sys.ipsr = 15 := by rw [he.sys]
  have hm : e.mem.read .w 0x20000004#32 = BitVec.ofNat 32 n := by
    rw [← hs.ticks]
    refine read_congr fun i hi => he.mem _ ?_
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp only [Size.bytes] at hi; omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hpc := he.pc
  have hit := he.it
  have hlr := he.lr
  have hsp := he.sp
  simp at hpc
  istep (i1bc h) [InHandler, hi, hpc]
  istep (i1c0 h) [InHandler, hi]
  istep (i1c4 h) [InHandler, hi, hm]
  istep (i1c6 h) [InHandler, hi]
  istep (i1c8 h) [InHandler, hi]
  refine .done ⟨⟨?_, by simp, ?_, rfl, ?_, rfl⟩, by simp [Size.trunc, BitVec.ofNat_add], by simp [he.trace, hs.trace]⟩
  · refine Eq.trans (step_at (i1ca h) (by rfl) (by exact hit)) ?_
    simp [exec, bxTo, State.get, hi, hlr]
  · intro j hj _ _ _
    have h0 : j ≠ 0 := by rintro rfl; exact absurd hj (by decide)
    have h1 : j ≠ 1 := by rintro rfl; exact absurd hj (by decide)
    simp [h0, h1]
  · intro a ha
    rw [hsp] at ha
    refine write_frame _ _ _ _ _ ?_
    simp only [Size.bytes, BitVec.toNat_sub, BitVec.toNat_ofNat] at ha ⊢
    omega

/-- One tick, seen from the interrupted main loop: same place, same registers, flags and ITSTATE,
the counter one higher. -/
theorem exception (hs : Loop o tr n t on s) (hpc : s.pc.getLsbD 0 = false) :
    Handled (cfg flash) 15 s fun u => Resumed s u ∧
      u.mem.read .w 0x20000004#32 = BitVec.ofNat 32 (n + 1) ∧ u.trace = tr ++ [.exc 15] := by
  have hsp := hs.sp
  have hy := hs.sys
  have hf : frameAt (cfg flash) s = 0x2002FFD8#32 := by
    simp [frameAt, framePad, hsp]
  have hv : (cfg flash).rom.read .w (s.sys.vtor + BitVec.ofNat 32 (4 * 15)) = 0x080001bd#32 := by
    rw [hy]; exact (by word h : (stm32f4 .v7m flash).rom.read .w 60#32 = 0x080001bd#32)
  refine handled (x := true) (N := 5) (vec := 0x080001bd#32)
    (E := fun m tr' _ => m.read .w 0x20000004#32 = BitVec.ofNat 32 (n + 1) ∧ tr' = tr ++ [.exc 15])
    ⟨by decide, by rw [hy], by rw [hy], by rw [hy], by rw [hy], ?_, by rw [hsp]; decide, hpc, ?_, ?_, ?_, hv,
      by rw [hv]; decide⟩ fun e he => handler h hf hs (hf ▸ he)
  · rw [canTake, hy]; rfl
  · rw [hf]
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (show kindIn stm32f4Regions _ 4 = some (.ram true); decide)
  · rw [hy]; exact (by decide : kindIn stm32f4Regions 60#32 4 = some .rom)
  · rw [hy]; exact (by decide : (60#32).toNat % 4 = 0)

end

/-! ### The system -/

/-- Expiration time of the software timer and next pin level once tick `n` is dealt with. -/
def due (n : Nat) : Nat := (n / 500 + 1) * 500
def level (n : Nat) : Nat := n / 500 % 2

theorem waiting (hn : n + 1000 < 2 ^ 32) : Waiting n (due n) := by
  unfold Waiting due; omega

/-- Main loop invariant after `n` ticks: everything they ask for is done, and the program is at any
of the eight places of a turn. -/
def Idle (d : Dev) (o : Word) (n : Nat) (s : State) : Prop :=
  n + 1001 < 2 ^ 32 ∧ Loop o (events d n) n (due n) (level n) s ∧ ∃ j, Phase n (due n) j s

/-- State when the handler of tick `n` returns: the main loop is at a place of a turn that began
before the tick, and the trace has the exception entry. -/
def Ticked (d : Dev) (o : Word) (n : Nat) (s : State) : Prop :=
  ∃ m, n = m + 1 ∧ n + 1001 < 2 ^ 32 ∧
    Loop o (events d m ++ [.exc 15]) n (due m) (level m) s ∧ ∃ j, Phase m (due m) j s

/-- Every place of the turn is one of the eight. -/
theorem Phase.le (hp : Phase m t j s) : j ≤ 7 := by
  match j, hp with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide

theorem Phase.even (hp : Phase m t j s) : s.pc.getLsbD 0 = false := by
  match j, hp with
  | 0, hp | 1, hp | 2, hp | 3, hp | 4, hp | 5, hp | 6, hp | 7, hp => rw [hp.1]; decide

theorem Phase.resumed {u : State} (hr : Resumed s u) (hp : Phase m t j s) : Phase m t j u := by
  have h1 := hr.r; have h2 := hr.pc; have h3 := hr.f; have h4 := hr.it
  match j, hp with
  | 0, hp | 1, hp | 2, hp | 3, hp | 4, hp | 5, hp | 6, hp | 7, hp =>
    simpa only [Phase, h1, h2, h3, h4] using hp

section
variable (h : Holds flash image)
include h

theorem idle_step (hs : Idle d o n s) : ∃ t, step (cfg flash) s = .next t ∧ Idle d o n t := by
  obtain ⟨hn, hl, j, hp⟩ := hs
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain ⟨u, h1, h2, h3⟩ := load_ticks h hl hp
    exact ⟨u, h1, hn, h2, 1, h3⟩
  · obtain ⟨u, h1, h2, h3⟩ := next_place h (waiting (by omega)) hl hj hp
    exact ⟨u, h1, hn, h2, _, h3⟩

theorem idle_exception (hn : n + 1002 < 2 ^ 32) (hs : Idle d o n s) :
    Handled (cfg flash) 15 s (Ticked d o (n + 1)) := by
  obtain ⟨-, hl, j, hp⟩ := hs
  obtain ⟨e, h1, m, u, h2, h3, hr, h4, h5⟩ := exception h hl hp.even
  refine ⟨e, h1, m, u, h2, h3, n, rfl, by omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h4, h5⟩, j, hp.resumed hr⟩
  · rw [hr.r, hl.r0]
  · rw [hr.r, hl.r1]
  · rw [hr.r, hl.r3]
  · rw [hr.r, hl.r12]
  · rw [hr.r, hl.sp]
  · rw [hr.r, hl.r14]
  · rw [hr.sys, hl.sys]

theorem settle (hs : Ticked d o n s) : Within (cfg flash) Any 29 s (Idle d o n) := by
  obtain ⟨m, rfl, hn, hl, j, hp⟩ := hs
  have hj := hp.le
  refine (Within.seq (finish h (waiting (by omega)) (8 - j) j s (by omega) hl hp) (M := 21) ?_)
  rintro u ⟨hl, hpc, hit⟩
  by_cases hd : (m + 1) % 500 = 0
  · have e1 : due m = m + 1 := by unfold due; omega
    have e2 : due (m + 1) = due m + 500 := by unfold due; omega
    have e3 : level (m + 1) = 1 - level m := by unfold level; omega
    rw [e1] at hl
    refine (fire h (by omega) (by omega) (by unfold level; omega) ⟨hl, hpc, hit⟩).post ?_
    rintro v ⟨hv, hq⟩
    refine ⟨hn, ?_, 0, hq⟩
    rw [e2, e1, e3]
    have e4 : ((m + 1) / 500 % 2 = 1) ↔ level m = 0 := by unfold level; omega
    simpa [events, tick, hd, e4] using hv
  · have e1 : due (m + 1) = due m := by unfold due; omega
    have e2 : level (m + 1) = level m := by unfold level; omega
    refine .done ⟨hn, ?_, 0, hpc, hit⟩
    rw [e1, e2]
    simpa [events, tick, hd] using hl

/-- Reset reaches the first instruction of `_reset` with SP at the end of SRAM. -/
theorem reset_state (s₀ : State) : ∃ s, reset (cfg flash) s₀ = .next s ∧
    At s₀.dev s₀.sys.spOther 0x08000268#32 0x20030000#32 0 [] s := by
  have w0 : (cfg flash).rom.read .w 0#32 = 0x20030000#32 := by word h
  have w1 : (cfg flash).rom.read .w 4#32 = 0x08000269#32 := by word h
  exact ⟨_, reset_next w0 w1 (by decide) s₀, rfl, rfl, by simp, rfl, rfl, rfl, rfl⟩

/-- **The LED timed by SysTick.** Reset the board from any state `s₀`, with the image in flash. The
machine reaches a state `e` right after the write that turns SysTick on. Take any list `gaps`, one
number per SysTick exception: how many instructions run in Thread mode between the last handler's
return (at first, `e`) and this exception. If every gap and the `tail` after the last exception have
at least 29 instructions, then the run under this schedule exists, so nothing faults, and at its end
the peripheral writes and exception entries so far are exactly `events`, in this order, and the
counter `s_ticks` is the number of exceptions.
SRAM, registers, flags, the rest of flash and all values that peripherals return are arbitrary.
`IRun.det` says that the run is the only one. -/
theorem systick (s₀ : State) : ∃ s, reset (cfg flash) s₀ = .next s ∧
    ∃ m e, Path (cfg flash) (fun x => enable ∉ x.trace) m s e ∧ enable ∈ e.trace ∧
      ∀ (gaps : List Nat) (tail : Nat), (∀ g ∈ gaps, 29 ≤ g) → 29 ≤ tail → gaps.length ≤ 4000000000 →
        ∃ t, IRun (cfg flash) tail (gaps.map (·, 15)) e t ∧ t.trace = events s₀.dev gaps.length ∧
          t.mem.read .w 0x20000004#32 = BitVec.ofNat 32 gaps.length := by
  obtain ⟨s, hr, hs⟩ := reset_state h s₀
  obtain ⟨m, -, a, h1, ha⟩ := (start h hs).seq fun _ => arm h
  obtain ⟨e, h2, he⟩ := turn_on h ha
  have hno : enable ∉ a.trace := by rw [ha.1.1.trace]; simp [setup, enable]
  refine ⟨s, hr, m + 1, e, (h1.without hno).trans ⟨hno, e, h2, rfl⟩, ?_, ?_⟩
  · rw [he.1.1.trace]; simp [setup]
  intro gaps tail hg ht hl
  have h0 : Within (cfg flash) Any 29 e (Idle s₀.dev s₀.sys.spOther 0) :=
    ((modes h he).seq fun _ => first h).mono (by decide) (fun _ => id)
      fun _ hx => ⟨by decide, hx.1, 0, hx.2⟩
  have hall : ∀ (gaps : List Nat) n, n + gaps.length ≤ 4000000000 →
      Allowed (fun (g _ : Nat) => g + 1) (fun g x => x = 15 ∧ g + 1002 < 2 ^ 32) (gaps.map (·, 15)) n := by
    intro gaps
    induction gaps with
    | nil => exact fun _ _ => trivial
    | cons g gaps ih =>
      intro n hn
      simp only [List.length_cons] at hn
      exact ⟨⟨rfl, by omega⟩, ih (n + 1) (by omega)⟩
  have hafter : ∀ (gaps : List Nat) n, after (fun (g _ : Nat) => g + 1) (gaps.map (·, 15)) n = n + gaps.length := by
    intro gaps
    induction gaps with
    | nil => exact fun _ => rfl
    | cons g gaps ih => intro n; simp only [List.map_cons, after, ih, List.length_cons]; omega
  obtain ⟨t, h3, h4⟩ := irun_of_contracts (cfg := cfg flash) (fun (g _ : Nat) => g + 1)
    (fun g x => x = 15 ∧ g + 1002 < 2 ^ 32) (Idle s₀.dev s₀.sys.spOther) (Ticked s₀.dev s₀.sys.spOther) 29
    (fun _ _ => idle_step h) (fun g x s hok hs => by obtain ⟨rfl, hn⟩ := hok; exact idle_exception h hn hs)
    (fun _ _ => settle h) tail ht (gaps.map (·, 15)) 0 e (hall gaps 0 (by omega))
    (fun x hx => by obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hx; exact hg g hg') h0
  rw [hafter, Nat.zero_add] at h4
  exact ⟨t, h3, h4.2.1.trace, h4.2.1.ticks⟩

end

#print axioms systick
end Systick
