import CortexM.Embedded.Run
import CortexM.Machine.Image
/-!
The STM32F4 board as a machine configuration, and reset.

What is assumed about the hardware is in this file: the memory map, that flash holds the bytes of the
image and nothing writes to it, that peripheral reads return some value, and that reset loads SP and
PC from the first two words of flash. Flash outside the image, SRAM, the general registers, the
flags and all peripheral values are arbitrary.
-/
namespace CortexM.Machine

/-- 2 MB flash at 0x08000000 and at its alias 0 (BOOT0 low), 192 KB SRAM, peripherals, and the
private peripheral bus. An access anywhere else is a fault in the model. -/
def stm32f4Regions : List Region :=
  [⟨0x08000000, 0x200000, .rom⟩, ⟨0x20000000, 0x30000, .ram true⟩, ⟨0x40000000, 0x20000000, .dev⟩,
   ⟨0xE0000000, 0x100000, .dev⟩, ⟨0, 0x200000, .rom⟩]

/-- `flash` gives the contents by address from 0x08000000. The alias shows the same bytes. -/
def stm32f4 (p : Profile) (flash : Mem) : Config where
  profile := p
  regions := stm32f4Regions
  rom := fun a => if a.toNat < 0x200000 then flash (a + 0x08000000) else flash a
  prioMask := 0xF0

/-- Flash holds the image. Its other bytes are arbitrary. -/
def Holds (flash : Mem) (img : Image) : Prop :=
  ∀ c ∈ img.code, ∀ a : Word, c.base.toNat ≤ a.toNat → a.toNat < c.base.toNat + c.size → flash a = img.rom a

/-- Such flash contents exist. -/
theorem holds_rom (img : Image) : Holds img.rom img := fun _ _ _ _ _ => rfl

/-- Reset from any earlier state `s`: SP and PC from the first two words of the vector table at
address 0, Thread mode with the main stack and all masks clear. Registers, flags, memory and the
peripherals keep whatever `s` has. -/
def reset (cfg : Config) (s : State) : Result :=
  let pc := cfg.rom.read .w 4
  if pc.getLsbD 0 = false then .fault .invalidState else
  .next { s with
    r := upd s.r 13 (cfg.rom.read .w 0 &&& 0xFFFFFFFC#32)
    pc := pc &&& 0xFFFFFFFE#32
    it := 0
    sys := { spOther := s.sys.spOther }
    excl := none
    reads := 0
    trace := [] }

theorem reset_next {cfg : Config} {sp pc : Word} (h0 : cfg.rom.read .w 0 = sp)
    (h1 : cfg.rom.read .w 4 = pc) (hb : pc.getLsbD 0 = true) (s : State) :
    reset cfg s = .next { s with
      r := upd s.r 13 (sp &&& 0xFFFFFFFC#32), pc := pc &&& 0xFFFFFFFE#32, it := 0
      sys := { spOther := s.sys.spOther }, excl := none, reads := 0, trace := [] } := by
  simp only [reset, h0, h1, hb]; rfl

/-! ### Reading the image -/

/-- Whether `[a, a + n)` lies in the image. -/
def Image.has (img : Image) (a : Word) (n : Nat) : Bool :=
  img.code.any fun c => decide (c.base.toNat ≤ a.toNat ∧ a.toNat + n ≤ c.base.toNat + c.size)

theorem Holds.byte {flash : Mem} {img : Image} (h : Holds flash img) {a : Word} {n i : Nat}
    (ha : img.has a n = true) (hi : i < n) (hb : a.toNat + n < 2 ^ 32) :
    flash (a + BitVec.ofNat 32 i) = img.rom (a + BitVec.ofNat 32 i) := by
  simp only [Image.has, List.any_eq_true, decide_eq_true_eq] at ha
  obtain ⟨c, hc, h1, h2⟩ := ha
  have e : (a + BitVec.ofNat 32 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact h c hc _ (by omega) (by omega)

theorem instrAt_congr {cfg cfg' : Config} {a : Word} (hp : cfg.profile = cfg'.profile)
    (hr : cfg.regions = cfg'.regions)
    (h : ∀ i < 4, cfg.rom (a + BitVec.ofNat 32 i) = cfg'.rom (a + BitVec.ofNat 32 i)) :
    instrAt cfg a = instrAt cfg' a := by
  have h0 : cfg.rom a = cfg'.rom a := by simpa using h 0 (by decide)
  have h1 : cfg.rom (a + 1) = cfg'.rom (a + 1) := h 1 (by decide)
  have h2 : cfg.rom (a + 2) = cfg'.rom (a + 2) := h 2 (by decide)
  have h3 : cfg.rom (a + 2 + 1) = cfg'.rom (a + 2 + 1) := by
    have := h 3 (by decide)
    rw [BitVec.add_assoc]; exact this
  unfold instrAt Config.kindAt
  rw [hp, hr, h0, h1, h2, h3]

/-- An instruction of the image, computed without the rest of flash. -/
theorem Holds.instr {flash : Mem} {img : Image} (h : Holds flash img) {p : Profile} {a : Word} {x}
    (hx : (img.has a 4 && decide (0x200000 ≤ a.toNat ∧ a.toNat < 0xFFFFFFF0) &&
      instrAt (stm32f4 p img.rom) a == some x) = true) : instrAt (stm32f4 p flash) a = some x := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx
  rw [← h4]
  refine instrAt_congr rfl rfl fun i hi => ?_
  have e : (a + BitVec.ofNat 32 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [stm32f4]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact h.byte h1 hi (by omega)

/-- A word of the image, at its address or through the alias at 0. -/
theorem Holds.word {flash : Mem} {img : Image} (h : Holds flash img) {p : Profile} {a v : Word}
    (hx : (let b := if a.toNat < 0x200000 then a + 0x08000000 else a
      img.has b 4 && decide (a.toNat + 4 ≤ 0x200000 ∨ 0x200000 ≤ a.toNat ∧ a.toNat < 0xFFFFFFF0) &&
      img.rom.read .w b == v) = true) : (stm32f4 p flash).rom.read .w a = v := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  obtain ⟨⟨h1, h2⟩, h4⟩ := hx
  rw [← h4]
  have key : ∀ i < 4, (stm32f4 p flash).rom (a + BitVec.ofNat 32 i) =
      img.rom ((if a.toNat < 0x200000 then a + 0x08000000 else a) + BitVec.ofNat 32 i) := by
    intro i hi
    have e : (a + BitVec.ofNat 32 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    simp only [stm32f4]
    by_cases hl : a.toNat < 0x200000
    · rw [ite_eq_left hl] at h1 ⊢
      rw [ite_eq_left (by omega)]
      have e2 : a + BitVec.ofNat 32 i + 0x08000000 = a + 0x08000000 + BitVec.ofNat 32 i := by
        rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 32 i), ← BitVec.add_assoc]
      rw [e2]
      refine h.byte h1 hi ?_
      rw [BitVec.toNat_add, show (0x08000000 : Word).toNat = 0x08000000 from rfl]; omega
    · rw [ite_eq_right hl] at h1 ⊢
      rw [ite_eq_right (by omega)]
      exact h.byte h1 hi (by omega)
  have k0 := key 0 (by decide)
  simp only [BitVec.add_zero] at k0
  have k1 := key 1 (by decide)
  have k2 := key 2 (by decide)
  have k3 := key 3 (by decide)
  simp only [Mem.read]
  exact congr (congrArg _ (congr (congrArg _ (congr (congrArg _ k3) k2)) k1)) k0

end CortexM.Machine
