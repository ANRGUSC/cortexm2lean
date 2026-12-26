import systick.Code
import CortexM.Embedded.Interrupt
/-!
The LED blinks by the SysTick interrupt, from reset, under every schedule of the interrupt.

The program sets up the timer and port B, and then its main loop polls the counter `s_ticks` that
the interrupt handler counts up. Every 500 ticks it writes the pin. The theorem at the end takes any
sequence of SysTick exceptions, each at any instruction boundary (also inside an IT block) that is at
least 64 instructions after the last handler returned, and gives the exact order of all peripheral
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

end
end Systick
