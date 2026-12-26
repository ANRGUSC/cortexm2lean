import CortexM.Embedded.Stm32
/-!
Symbolic execution on the board. `istep i h [facts]` executes the instruction that the listing
theorem `i` names, in a goal `Within cfg P (N + 1) s Q`, and simplifies the next state. Addresses
have to be known. `facts` are the equations about the registers and memory of the start state.
-/
namespace CortexM.Machine

variable {p : Profile} {flash : Mem} {s : State} {st : Bool} {sz : Size} {a v : Word}

theorem board_load_dev (hk : kindIn stm32f4Regions a sz.bytes = some .dev)
    (ha : a.toNat % sz.bytes = 0) : s.load (stm32f4 p flash) st sz a =
      .ok (sz.trunc (s.dev s.reads a), { s with reads := s.reads + 1 }) := by
  have hk : (stm32f4 p flash).kindAt a sz.bytes = some .dev := hk
  simp [-Size.bytes, State.load, hk, ha]

theorem board_load_ram (hk : kindIn stm32f4Regions a sz.bytes = some (.ram true))
    (ha : a.toNat % sz.bytes = 0) : s.load (stm32f4 p flash) st sz a = .ok (s.mem.read sz a, s) :=
  load_ram hk fun _ => ha

theorem board_load_rom (hk : kindIn stm32f4Regions a sz.bytes = some .rom)
    (ha : a.toNat % sz.bytes = 0) :
    s.load (stm32f4 p flash) st sz a = .ok ((stm32f4 p flash).rom.read sz a, s) :=
  load_rom hk fun _ => ha

theorem board_store_ram (hk : kindIn stm32f4Regions a sz.bytes = some (.ram true))
    (ha : a.toNat % sz.bytes = 0) : s.store (stm32f4 p flash) st sz a v =
      .ok { s with mem := Mem.write s.mem sz a v } := store_ram hk fun _ => ha

theorem board_store_dev (hk : kindIn stm32f4Regions a sz.bytes = some .dev)
    (ha : a.toNat % sz.bytes = 0) (hv : a ≠ 0xE000ED08#32) : s.store (stm32f4 p flash) st sz a v =
      .ok { s with trace := s.trace ++ [.write sz.bytes a (sz.trunc v)] } := by
  have hk : (stm32f4 p flash).kindAt a sz.bytes = some .dev := hk
  simp [-Size.bytes, State.store, hk, ha, State.devWrite, hv]

/-- One line of an instruction listing, from `h : Holds flash image`. -/
macro "code" h:ident : tactic => `(tactic| exact Holds.instr $h (by decide +kernel))

/-- A word of the image, from `h : Holds flash image`. -/
macro "word" h:ident : tactic => `(tactic| exact Holds.word $h (by decide +kernel))

/-- Rewrites the state after an instruction. -/
macro "ssimp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp -implicitDefEqProofs (disch := decide) [exec, State.get, Opnd.val, Opnd.carry, Alu.val, Alu.flags, State.wr,
    State.pcA, Addr.ea, Addr.wb, Sh.val, Sh.carry, State.storeWords, State.loadRegs, State.setR,
    board_load_dev, board_load_ram, board_load_rom, board_store_ram, board_store_dev,
    read_write_disj, Size.trunc, Instr.itOk, Instr.noFlags, Instr.isBkpt, itAdvance, condOf,
    List.append_assoc, $ls,*])

/-- One instruction outside IT blocks, in a goal `(step cfg s).andThen Q`. -/
macro "xstep" i:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (rw [step_at $i (by first | rfl | assumption) (by first | rfl | assumption)]
   ssimp [$ls,*]))

/-- One instruction inside an IT block. The facts have to give ITSTATE and the flags if the state
does not show them. -/
macro "xitstep" i:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (first
    | rw [step_eq_issue $i]
    | rw [step_eq_issue (by simp only [$ls,*]; exact $i)]
   simp only [issue, execIt]
   ssimp [$ls,*]))

macro "istep" i:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Within.next (by first | trivial | assumption | simp [$ls,*]) ?_
   xstep $i [$ls,*]))

macro "itstep" i:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Within.next (by first | trivial | assumption | simp [$ls,*]) ?_
   xitstep $i [$ls,*]))

end CortexM.Machine
