import CortexM.Embedded.Host
import CortexM.Embedded.Tactic
/-! Symbolic execution on `plainBoard`, see `CortexM.Embedded.Host`. -/
namespace CortexM.Machine

/-- `exec` for a load that is not a jump. As a theorem about every address, because the kernel takes very
long to compute `exec` with the offset 0xFFFFFFFF. -/
theorem exec_ldr (cfg : Config) (sz : Size) (sg : Bool) (rt : Reg) (a : Addr) (len : Word) (s : State)
    (h : rt ≠ 15) : exec cfg (.ldr sz sg rt a) len s =
      match s.load cfg cfg.strict sz (a.ea s) with
      | .error k => .fault k
      | .ok (v, t) => ((a.wb s t).wr rt (if sg then sz.sext v else v)).adv len := by
  simp only [exec]
  cases s.load cfg cfg.strict sz (a.ea s) with
  | error k => rfl
  | ok v => simp only [h, ite_false]

/-- One line of an instruction listing, from `h : Holds flash image`. -/
macro "pcode" h:ident : tactic => `(tactic| exact Holds.plain_instr $h (by decide +kernel))

/-- A value in flash, from `h : Holds flash image`. -/
macro "pword" h:ident : tactic => `(tactic| exact Holds.plain_read $h (by decide +kernel))

macro "hsimp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp -implicitDefEqProofs (disch := decide) [↓exec_ldr, exec, State.get, Opnd.val, Opnd.carry, alu_and,
    alu_orr, alu_eor, alu_bic, alu_orn, alu_add, alu_sub, alu_rsb, alu_adc, alu_sbc, Alu.flags,
    State.wr, State.pcA, Addr.ea, Addr.wb, Sh.val, Sh.carry, State.storeWords, State.loadRegs,
    State.setR, plain_load_ram, plain_load_rom, plain_store_ram,
    read_write_disj, Size.trunc, Instr.itOk, Instr.noFlags, Instr.isBkpt, itAdvance, condOf, Un.val, $ls,*])

macro "hxstep" i:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (rw [step_at $i (by first | rfl | assumption) (by first | rfl | assumption)]
   hsimp [$ls,*]))

macro "hstep" i:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Reach.next ?_
   hxstep $i [$ls,*]))

macro "hitstep" i:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Reach.next ?_
   first
    | rw [step_eq_issue $i]
    | rw [step_eq_issue (by simp only [$ls,*]; exact $i)]
   simp only [issue, execIt]
   hsimp [$ls,*]))

end CortexM.Machine
