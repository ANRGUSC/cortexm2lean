import blinky.Code
/-!
The blinking LED, from reset, for ever.

`event d i` is peripheral write number `i` after reset, where `d` gives the values that peripheral
reads return. The theorems at the end say that the linked image does exactly these writes, in this
order, without a fault, for every content of SRAM and of the rest of flash, every register value and
every `d`. The program is ARMv6-M code. Both architecture profiles are covered, the board has an
ARMv7-M core.
-/
namespace Blinky
open CortexM.Machine

/-- What the peripherals return: `d n a` is the value of read number `n` when it is at address `a`. -/
abbrev Dev := Nat → Word → Word

/-- Peripheral write number `i`: clock of port B on, mode of pin 7 cleared, mode of pin 7 set to
output, and then the pin high, low, high and so on. -/
def event (d : Dev) : Nat → Ev
  | 0 => .write 4 0x40023830#32 (d 0 0x40023830#32 ||| 0x2#32)
  | 1 => .write 4 0x40020400#32 (d 1 0x40020400#32 &&& ~~~0xC000#32)
  | 2 => .write 4 0x40020400#32 (d 2 0x40020400#32 ||| 0x4000#32)
  | i + 3 => .write 4 0x40020418#32 (if i % 2 = 0 then 0x80#32 else 0x800000#32)

/-- The first `k` writes. -/
def events (d : Dev) (k : Nat) : List Ev := (List.range k).map (event d)

theorem events_succ (d : Dev) (k : Nat) : events d k ++ [event d k] = events d (k + 1) := by
  simp [events, List.range_succ]

variable {p : Profile} {flash : Mem} {P : State → Prop} {d : Dev} {k c : Nat} {s : State}

/-- The parts of the state that every block keeps or states: position, stack pointer, trace. -/
structure At (d : Dev) (pc sp : Word) (reads k : Nat) (s : State) : Prop where
  pc : s.pc = pc
  it : s.it = 0
  sp : s.r 13 = sp
  dev : s.dev = d
  reads : s.reads = reads
  trace : s.trace = events d k

/-- Main loop: `k` writes done, and the constants of the loop in R0 to R2. -/
structure Loop (d : Dev) (pc : Word) (k : Nat) (s : State) : Prop extends At d pc 0x2002FFF0#32 3 k s where
  r0 : s.r 0 = 0x40020400#32
  r1 : s.r 1 = 1#32
  r2 : s.r 2 = 999999#32

theorem ofNat_succ_ne {c : Nat} (hc : c + 1 < 2 ^ 32) : BitVec.ofNat 32 (c + 1) ≠ 0#32 := by
  intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega

theorem ofNat_succ_sub (c : Nat) : BitVec.ofNat 32 (c + 1) - 1#32 = BitVec.ofNat 32 c := by
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

/-! ### Contracts of the blocks -/

section
variable (h : Holds flash image)
include h

/-- Startup code: `.data` and `.bss` are empty, so it only calls `main`. -/
theorem start (hs : At d 0x08000214#32 0x20030000#32 0 0 s) :
    Within (stm32f4 p flash) Any 11 s (At d 0x080001bc#32 0x2002FFF8#32 0 0) := by
  obtain ⟨hpc, hit, hsp, hd, hr, ht⟩ := hs
  have w0 : (stm32f4 p flash).rom.read .w 0x0800023c#32 = 0x20000000#32 := by word h
  have w1 : (stm32f4 p flash).rom.read .w 0x08000240#32 = 0x20000000#32 := by word h
  have w2 : (stm32f4 p flash).rom.read .w 0x08000244#32 = 0x20000000#32 := by word h
  have w3 : (stm32f4 p flash).rom.read .w 0x08000248#32 = 0x20000000#32 := by word h
  istep (i214 h) [hsp, hpc]
  istep (i216 h) [hsp]
  istep (i218 h) [w0]
  istep (i21a h) [w1]
  istep (i21c h) []
  istep (i21e h) [Cond.holds, subFlags]
  istep (i226 h) [w2]
  istep (i228 h) [w3]
  istep (i22a h) []
  istep (i22c h) [Cond.holds, subFlags]
  istep (i238 h) []
  exact .done ⟨rfl, by simp [hit], by simp, hd, hr, ht⟩

/-- `RCC->AHB1ENR |= BIT(1)` -/
theorem clock (hs : At d 0x080001bc#32 0x2002FFF8#32 0 0 s) :
    Within (stm32f4 p flash) Any 6 s (At d 0x080001c8#32 0x2002FFF0#32 1 1) := by
  obtain ⟨hpc, hit, hsp, hd, hr, ht⟩ := hs
  have w : (stm32f4 p flash).rom.read .w 0x08000208#32 = 0x40023830#32 := by word h
  istep (i1bc h) [hsp, hpc]
  istep (i1be h) [w]
  istep (i1c0 h) [hr, hd]
  istep (i1c2 h) []
  istep (i1c4 h) []
  istep (i1c6 h) []
  exact .done ⟨rfl, hit, by simp, rfl, rfl, by simp [← events_succ, ht, event, BitVec.or_comm]⟩

/-- `GPIOB->MODER &= ~(3 << 14)` -/
theorem clear (hs : At d 0x080001c8#32 0x2002FFF0#32 1 1 s) :
    Within (stm32f4 p flash) Any 6 s fun t => At d 0x080001d4#32 0x2002FFF0#32 2 2 t ∧
      t.r 0 = 0x40020400#32 := by
  obtain ⟨hpc, hit, hsp, hd, hr, ht⟩ := hs
  have w : (stm32f4 p flash).rom.read .w 0x0800020c#32 = 0x40020400#32 := by word h
  istep (i1c8 h) [hpc]
  istep (i1ca h) []
  istep (i1cc h) [w]
  istep (i1ce h) [hr, hd]
  istep (i1d0 h) []
  istep (i1d2 h) []
  exact .done ⟨⟨rfl, hit, by simp [hsp], rfl, rfl, by simp [← events_succ, ht, event]⟩, by simp⟩

/-- `GPIOB->MODER |= 1 << 14`, and the loop constants. -/
theorem output (hs : At d 0x080001d4#32 0x2002FFF0#32 2 2 s) (h0 : s.r 0 = 0x40020400#32) :
    Within (stm32f4 p flash) Any 6 s (Loop d 0x080001e0#32 3) := by
  obtain ⟨hpc, hit, hsp, hd, hr, ht⟩ := hs
  have w : (stm32f4 p flash).rom.read .w 0x08000210#32 = 999999#32 := by word h
  istep (i1d4 h) [hpc]
  istep (i1d6 h) []
  istep (i1d8 h) [hr, hd, h0]
  istep (i1da h) []
  istep (i1dc h) [h0]
  istep (i1de h) [w]
  exact .done ⟨⟨rfl, hit, by simp [hsp], rfl, rfl, by simp [← events_succ, ht, event]⟩,
    by simp [h0], by simp, by simp⟩

/-- Pin high, and the start of the first delay. -/
theorem high (hs : Loop d 0x080001e0#32 (2 * k + 3) s) :
    Within (stm32f4 p flash) Any 3 s fun t => Loop d 0x080001e6#32 (2 * k + 4) t ∧
      t.mem.read .w 0x2002FFF0#32 = 999999#32 := by
  obtain ⟨⟨hpc, hit, hsp, hd, hr, ht⟩, h0, h1, h2⟩ := hs
  istep (i1e0 h) [hpc]
  istep (i1e2 h) [h0]
  istep (i1e4 h) [hsp]
  exact .done ⟨⟨⟨rfl, hit, by simp [hsp], hd, hr,
    by simp [← events_succ d (2 * k + 3), ht, event]⟩, by simp [h0], by simp [h1], by simp [h2]⟩,
    by simp [h2, Size.trunc]⟩

/-- Pin low, and the start of the second delay. -/
theorem low (hs : Loop d 0x080001f4#32 (2 * k + 4) s) :
    Within (stm32f4 p flash) Any 3 s fun t => Loop d 0x080001fa#32 (2 * k + 5) t ∧
      t.mem.read .w 0x2002FFF4#32 = 999999#32 := by
  obtain ⟨⟨hpc, hit, hsp, hd, hr, ht⟩, h0, h1, h2⟩ := hs
  istep (i1f4 h) [hpc, h1]
  istep (i1f6 h) [h0]
  istep (i1f8 h) [hsp]
  exact .done ⟨⟨⟨rfl, hit, by simp [hsp], hd, hr,
    by simp [← events_succ d (2 * k + 4), ht, event]⟩, by simp [h0], by simp [h1], by simp [h2]⟩,
    by simp [h2, Size.trunc]⟩

/-- The delay loops: `c` turns to go. They write nothing but their own counter. -/
theorem delay1 (hs : Loop d 0x080001e6#32 k s ∧ s.mem.read .w 0x2002FFF0#32 = 999999#32) :
    Within (stm32f4 p flash) Any (999999 * 7 + 5) s (Loop d 0x080001f4#32 k) := by
  refine Within.seq (Within.count (cfg := stm32f4 p flash) (P := Any)
    (fun c s => c < 2 ^ 32 ∧ Loop d 0x080001e6#32 k s ∧ s.mem.read .w 0x2002FFF0#32 = BitVec.ofNat 32 c)
    7 ?_ 999999 s ⟨by decide, hs⟩) ?_
  · rintro c s ⟨hc, ⟨⟨hpc, hit, hsp, hd, hr, ht⟩, h0, h1, h2⟩, hm⟩
    have hz := ofNat_succ_ne hc
    have hq := ofNat_succ_sub c
    istep (i1e6 h) [hpc, hsp, hm]
    istep (i1e8 h) [hq]
    istep (i1ea h) [hsp]
    istep (i1ec h) []
    istep (i1ee h) [Cond.holds, subFlags, hz]
    istep (i1f0 h) []
    istep (i1f2 h) [Cond.holds]
    exact .done ⟨by omega, ⟨⟨rfl, hit, by simp [hsp], hd, hr, ht⟩, by simp [h0], by simp [h1],
      by simp [h2]⟩, by simp [Size.trunc]⟩
  · rintro s ⟨-, ⟨⟨hpc, hit, hsp, hd, hr, ht⟩, h0, h1, h2⟩, hm⟩
    istep (i1e6 h) [hpc, hsp, hm]
    istep (i1e8 h) []
    istep (i1ea h) [hsp]
    istep (i1ec h) []
    istep (i1ee h) [Cond.holds, subFlags]
    exact .done ⟨⟨rfl, hit, by simp [hsp], hd, hr, ht⟩, by simp [h0], by simp [h1], by simp [h2]⟩

theorem delay2 (hs : Loop d 0x080001fa#32 k s ∧ s.mem.read .w 0x2002FFF4#32 = 999999#32) :
    Within (stm32f4 p flash) Any (999999 * 7 + 5) s (Loop d 0x080001e0#32 k) := by
  refine Within.seq (Within.count (cfg := stm32f4 p flash) (P := Any)
    (fun c s => c < 2 ^ 32 ∧ Loop d 0x080001fa#32 k s ∧ s.mem.read .w 0x2002FFF4#32 = BitVec.ofNat 32 c)
    7 ?_ 999999 s ⟨by decide, hs⟩) ?_
  · rintro c s ⟨hc, ⟨⟨hpc, hit, hsp, hd, hr, ht⟩, h0, h1, h2⟩, hm⟩
    have hz := ofNat_succ_ne hc
    have hq := ofNat_succ_sub c
    istep (i1fa h) [hpc, hsp, hm]
    istep (i1fc h) [hq]
    istep (i1fe h) [hsp]
    istep (i200 h) []
    istep (i202 h) [Cond.holds, subFlags, hz]
    istep (i204 h) []
    istep (i206 h) [Cond.holds]
    exact .done ⟨by omega, ⟨⟨rfl, hit, by simp [hsp], hd, hr, ht⟩, by simp [h0], by simp [h1],
      by simp [h2]⟩, by simp [Size.trunc]⟩
  · rintro s ⟨-, ⟨⟨hpc, hit, hsp, hd, hr, ht⟩, h0, h1, h2⟩, hm⟩
    istep (i1fa h) [hpc, hsp, hm]
    istep (i1fc h) []
    istep (i1fe h) [hsp]
    istep (i200 h) []
    istep (i202 h) [Cond.holds, subFlags]
    exact .done ⟨⟨rfl, hit, by simp [hsp], hd, hr, ht⟩, by simp [h0], by simp [h1], by simp [h2]⟩

/-! ### The whole program, from the contracts of the blocks -/

/-- Instructions for one turn of the main loop: two pin writes and two delays. -/
def turnBound : Nat := 2 * (3 + (999999 * 7 + 5))

/-- First half of a turn: pin high and a delay. -/
theorem on_ (hs : Loop d 0x080001e0#32 (2 * k + 3) s) :
    Within (stm32f4 p flash) Any (3 + (999999 * 7 + 5)) s (Loop d 0x080001f4#32 (2 * k + 4)) :=
  (high h hs).seq fun _ => delay1 h

/-- Second half of a turn: pin low and a delay. -/
theorem off_ (hs : Loop d 0x080001f4#32 (2 * k + 4) s) :
    Within (stm32f4 p flash) Any (3 + (999999 * 7 + 5)) s (Loop d 0x080001e0#32 (2 * (k + 1) + 3)) :=
  (low h hs).seq fun _ => delay2 h

theorem turn (hs : Loop d 0x080001e0#32 (2 * k + 3) s) :
    Within (stm32f4 p flash) Any turnBound s (Loop d 0x080001e0#32 (2 * (k + 1) + 3)) :=
  ((on_ h hs).seq fun _ => off_ h).mono (by unfold turnBound; omega) (fun _ => id) (fun _ => id)

/-- After reset some state has exactly the first `k` writes behind it. -/
theorem reaches (hs : At d 0x08000214#32 0x20030000#32 0 0 s) (k : Nat) :
    ∃ N, Within (stm32f4 p flash) Any N s fun t => t.trace = events d k := by
  have w0 := start (p := p) h hs
  have w1 := w0.seq fun _ => clock h
  have w2 := w1.seq fun _ => clear h
  have w3 := w2.seq fun _ ht => output h ht.1 ht.2
  have loop : ∀ i, ∃ N, Within (stm32f4 p flash) Any N s (Loop d 0x080001e0#32 (2 * i + 3)) := by
    intro i
    induction i with
    | zero => exact ⟨_, w3⟩
    | succ i ih => obtain ⟨N, w⟩ := ih; exact ⟨_, w.seq fun _ => turn h⟩
  match k with
  | 0 => exact ⟨_, w0.post fun _ h => h.trace⟩
  | 1 => exact ⟨_, w1.post fun _ h => h.trace⟩
  | 2 => exact ⟨_, w2.post fun _ h => h.1.trace⟩
  | k + 3 =>
    obtain ⟨N, w⟩ := loop (k / 2)
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · exact ⟨_, w.post fun _ h => by rw [h.trace, show 2 * (k / 2) + 3 = k + 3 by omega]⟩
    · exact ⟨_, (w.seq fun _ => on_ h).post fun _ h => by
        rw [h.trace, show 2 * (k / 2) + 4 = k + 3 by omega]⟩

/-- After reset any number of instructions can be executed, and what was written is always a
beginning of the endless sequence of `event`. -/
theorem always (hs : At d 0x08000214#32 0x20030000#32 0 0 s) (n : Nat) :
    ∃ t, Path (stm32f4 p flash) Any n s t ∧ t.trace = events d t.trace.length := by
  have w := (((start (p := p) h hs).seq fun _ => clock h).seq fun _ => clear h).seq fun _ ht => output h ht.1 ht.2
  obtain ⟨t, h1, m, -, u, h2, k, hu⟩ := forever (cfg := stm32f4 p flash)
    (fun s => ∃ k, Loop d 0x080001e0#32 (2 * k + 3) s) turnBound (fun s ⟨k, hs⟩ =>
      (turn h hs).first (fun t => t.trace) (fun t ht e => by
        have := congrArg List.length e
        simp [hs.trace, ht.trace, events] at this; omega) |>.imp fun _ ⟨a, b⟩ => ⟨a, b.post fun _ h => ⟨_, h⟩⟩)
    n s (w.mono (by decide) (fun _ => id) fun _ h => ⟨0, h⟩)
  refine ⟨t, h1, ?_⟩
  have := h2.trace
  rw [hu.trace, List.prefix_iff_eq_take] at this
  have hl := congrArg List.length this
  simp only [events, ← List.map_take, List.take_range, List.length_map, List.length_range] at this hl ⊢
  rwa [← hl] at this

/-! ### From reset -/

/-- Reset reaches the first instruction of `_reset` with SP at the end of SRAM. -/
theorem reset_state (s₀ : State) : ∃ s, reset (stm32f4 p flash) s₀ = .next s ∧
    At s₀.dev 0x08000214#32 0x20030000#32 0 0 s := by
  have w0 : (stm32f4 p flash).rom.read .w 0#32 = 0x20030000#32 := by word h
  have w1 : (stm32f4 p flash).rom.read .w 4#32 = 0x08000215#32 := by word h
  exact ⟨_, reset_next w0 w1 (by decide) s₀, rfl, rfl, by simp, rfl, rfl, rfl⟩

/-- **The blinking LED.** Reset the board from any state `s₀`, with the image in flash. Then
1. for every `k` the machine reaches a state in which the peripheral writes so far are exactly the
   first `k` of the endless sequence `event`, and
2. every number `n` of instructions can be executed, so nothing faults, and the writes so far are
   always the first ones of that sequence.
SRAM, registers, flags, the rest of flash and all values that peripherals return are arbitrary. -/
theorem blinky (s₀ : State) : ∃ s, reset (stm32f4 p flash) s₀ = .next s ∧
    (∀ k, ∃ n t, Path (stm32f4 p flash) Any n s t ∧ t.trace = events s₀.dev k) ∧
    (∀ n, ∃ t, Path (stm32f4 p flash) Any n s t ∧ t.trace = events s₀.dev t.trace.length) := by
  obtain ⟨s, hr, hs⟩ := reset_state h s₀
  refine ⟨s, hr, fun k => ?_, always h hs⟩
  obtain ⟨N, n, -, t, h1, h2⟩ := reaches h hs k
  exact ⟨n, t, h1, h2⟩

end

#print axioms blinky
end Blinky
