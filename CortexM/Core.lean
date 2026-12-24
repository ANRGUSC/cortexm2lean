import Std

/-!
Executable register-only Thumb subset common to ARMv6-M and ARMv7E-M.
See docs/semantics.md for scope, assumptions, and BSD-licensed ARM2Lean
provenance. No memory, fetch, exceptions, IT state, or timing model.
-/
namespace CortexM

abbrev Word := BitVec 32
abbrev Halfword := BitVec 16
abbrev Reg := Fin 8

-- Reused from ARM2Lean/Arm2Lean/Model.lean (BSD-3-Clause).
structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Low registers, APSR NZCV, and address of the next instruction. -/
structure State where
  regs : Reg → Word
  flags : Flags
  pc : Word
  deriving Inhabited

def State.zero : State := ⟨fun _ => 0, ⟨false, false, false, false⟩, 0⟩

/-- All eight low registers are writable (no zero register). -/
def State.write (s : State) (r : Reg) (value : Word) : State :=
  { s with regs := fun i => if i = r then value else s.regs i }

inductive Instr where
  | nop
  | movImm (rd : Reg) (imm : BitVec 8)
  | cmpImm (rn : Reg) (imm : BitVec 8)
  | addImm (rd : Reg) (imm : BitVec 8)
  | subImm (rd : Reg) (imm : BitVec 8)
  | movReg (rd rm : Reg)
  | addReg (rd rn rm : Reg)
  | subReg (rd rn rm : Reg)
  | addImm3 (rd rn : Reg) (imm : BitVec 3)
  | subImm3 (rd rn : Reg) (imm : BitVec 3)
  | lslImm (rd rm : Reg) (imm : BitVec 5)
  | lsrImm (rd rm : Reg) (imm : BitVec 5)
  | asrImm (rd rm : Reg) (imm : BitVec 5)
  | andReg (rd rm : Reg)
  | eorReg (rd rm : Reg)
  | lslReg (rd rm : Reg)
  | lsrReg (rd rm : Reg)
  | asrReg (rd rm : Reg)
  | adcReg (rd rm : Reg)
  | sbcReg (rd rm : Reg)
  | rorReg (rd rm : Reg)
  | tstReg (rn rm : Reg)
  | negReg (rd rm : Reg)
  | cmpReg (rn rm : Reg)
  | cmnReg (rn rm : Reg)
  | orrReg (rd rm : Reg)
  | mulReg (rd rm : Reg)
  | bicReg (rd rm : Reg)
  | mvnReg (rd rm : Reg)
  deriving Repr, DecidableEq

/-- Adapted from ARM2Lean/Arm2Lean/Model.lean for 3-bit Thumb low registers. -/
def regAt (w : Halfword) (lsb : Nat) : Reg := (w.extractLsb' lsb 3).toFin

/-- Recognize only exact 16-bit encodings of the documented subset. In
particular, no 32-bit prefixes or IT instructions are accepted. -/
def decode (w : Halfword) : Option Instr :=
  let rd := regAt w 0
  let rn := regAt w 3
  let rm := regAt w 6
  let rd8 := regAt w 8
  let imm3 := w.extractLsb' 6 3
  let imm5 := w.extractLsb' 6 5
  let imm8 := w.extractLsb' 0 8
  if w == 0xbf00 then some .nop
  else if w &&& 0xf800 == 0x0000 then
    some (if imm5 == 0 then .movReg rd rn else .lslImm rd rn imm5)
  else if w &&& 0xf800 == 0x0800 then some (.lsrImm rd rn imm5)
  else if w &&& 0xf800 == 0x1000 then some (.asrImm rd rn imm5)
  else if w &&& 0xfe00 == 0x1800 then some (.addReg rd rn rm)
  else if w &&& 0xfe00 == 0x1a00 then some (.subReg rd rn rm)
  else if w &&& 0xfe00 == 0x1c00 then some (.addImm3 rd rn imm3)
  else if w &&& 0xfe00 == 0x1e00 then some (.subImm3 rd rn imm3)
  else if w &&& 0xf800 == 0x2000 then some (.movImm rd8 imm8)
  else if w &&& 0xf800 == 0x2800 then some (.cmpImm rd8 imm8)
  else if w &&& 0xf800 == 0x3000 then some (.addImm rd8 imm8)
  else if w &&& 0xf800 == 0x3800 then some (.subImm rd8 imm8)
  else if w &&& 0xfc00 == 0x4000 then
    match (w.extractLsb' 6 4).toNat with
    | 0 => some (.andReg rd rn)
    | 1 => some (.eorReg rd rn)
    | 2 => some (.lslReg rd rn)
    | 3 => some (.lsrReg rd rn)
    | 4 => some (.asrReg rd rn)
    | 5 => some (.adcReg rd rn)
    | 6 => some (.sbcReg rd rn)
    | 7 => some (.rorReg rd rn)
    | 8 => some (.tstReg rd rn)
    | 9 => some (.negReg rd rn)
    | 10 => some (.cmpReg rd rn)
    | 11 => some (.cmnReg rd rn)
    | 12 => some (.orrReg rd rn)
    | 13 => some (.mulReg rd rn)
    | 14 => some (.bicReg rd rn)
    | 15 => some (.mvnReg rd rn)
    | _ => none
  else none

/-- NZCV for width-limited addition or subtraction. C means no borrow on SUB.
Reused from ARM2Lean/Arm2Lean/Exec.lean (BSD-3-Clause). -/
def arithFlags {n : Nat} (sub : Bool) (a b result : BitVec n) : Flags :=
  { n := result.msb
    z := result == 0
    c := if sub then decide (b ≤ a) else decide (result < a)
    v := ((a.msb != b.msb) == sub) && (result.msb != a.msb) }

/-- N and Z update; C and V are preserved (logical and multiply operations). -/
def nzFlags (f : Flags) (result : Word) : Flags :=
  { f with n := result.msb, z := result == 0 }

/-- Addition with incoming carry. Unsigned carry and signed overflow are
computed in an unbounded domain before the wrapped 32-bit result is returned. -/
def addWithCarry (a b : Word) (carry : Bool) : Word × Flags :=
  let k : Nat := if carry then 1 else 0
  let r := a + b + BitVec.ofNat 32 k
  let signedSum : Int := a.toInt + b.toInt + Int.ofNat k
  (r, ⟨r.msb, r == 0, decide (a.toNat + b.toNat + k ≥ 2^32),
    decide (signedSum < -(2^31 : Int) ∨ signedSum ≥ (2^31 : Int))⟩)

/-- Shift carry is distinct from the result and must handle counts 0, 32,
and >32. The arithmetic right shift is sign extending. -/
def lsl (x : Word) (n : Nat) (carry : Bool) : Word × Bool :=
  if n = 0 then (x, carry)
  else (x <<< n, if n ≤ 32 then x.getLsbD (32-n) else false)

def lsr (x : Word) (n : Nat) (carry : Bool) : Word × Bool :=
  if n = 0 then (x, carry)
  else (x >>> n, if n ≤ 32 then x.getLsbD (n-1) else false)

def asr (x : Word) (n : Nat) (carry : Bool) : Word × Bool :=
  if n = 0 then (x, carry)
  else (x.sshiftRight n, if n ≥ 32 then x.msb else x.getLsbD (n-1))

def ror (x : Word) (n : Nat) (carry : Bool) : Word × Bool :=
  if n = 0 then (x, carry)
  else let r := x.rotateRight (n % 32); (r, r.msb)

/-- Register-controlled shifts use the least significant byte of the count. -/
def regShiftCount (w : Word) : Nat := (w.extractLsb' 0 8).toNat

/-- LSR/ASR immediate forms encode shift by 32 as a zero field. -/
def immRightCount (w : BitVec 5) : Nat := if w == 0 then 32 else w.toNat

def setNZ (s : State) (rd : Reg) (value : Word) : State :=
  { s.write rd value with flags := nzFlags s.flags value }

def shiftDest (s : State) (rd : Reg) (res : Word × Bool) : State :=
  { setNZ s rd res.1 with flags := { nzFlags s.flags res.1 with c := res.2 } }

def arith (s : State) (rd : Reg) (a b : Word) (sub : Bool) : State :=
  let value := if sub then a - b else a + b
  { s.write rd value with flags := arithFlags sub a b value }

def compare (s : State) (a b : Word) (sub : Bool) : State :=
  { s with flags := arithFlags sub a b (if sub then a-b else a+b) }

/-- Effects on registers/flags; PC sequencing is in step. All operations use
entry-state operands, including overlapping source and destination registers. -/
def exec (i : Instr) (s : State) : State :=
  match i with
  | .nop => s
  | .movImm rd k => setNZ s rd (k.zeroExtend 32)
  | .movReg rd rm => setNZ s rd (s.regs rm)
  | .cmpImm rn k => compare s (s.regs rn) (k.zeroExtend 32) true
  | .addImm rd k => arith s rd (s.regs rd) (k.zeroExtend 32) false
  | .subImm rd k => arith s rd (s.regs rd) (k.zeroExtend 32) true
  | .addReg rd rn rm => arith s rd (s.regs rn) (s.regs rm) false
  | .subReg rd rn rm => arith s rd (s.regs rn) (s.regs rm) true
  | .addImm3 rd rn k => arith s rd (s.regs rn) (k.zeroExtend 32) false
  | .subImm3 rd rn k => arith s rd (s.regs rn) (k.zeroExtend 32) true
  | .lslImm rd rm k => shiftDest s rd (lsl (s.regs rm) k.toNat s.flags.c)
  | .lsrImm rd rm k => shiftDest s rd (lsr (s.regs rm) (immRightCount k) s.flags.c)
  | .asrImm rd rm k => shiftDest s rd (asr (s.regs rm) (immRightCount k) s.flags.c)
  | .andReg rd rm => setNZ s rd (s.regs rd &&& s.regs rm)
  | .eorReg rd rm => setNZ s rd (s.regs rd ^^^ s.regs rm)
  | .lslReg rd rm => shiftDest s rd (lsl (s.regs rd) (regShiftCount (s.regs rm)) s.flags.c)
  | .lsrReg rd rm => shiftDest s rd (lsr (s.regs rd) (regShiftCount (s.regs rm)) s.flags.c)
  | .asrReg rd rm => shiftDest s rd (asr (s.regs rd) (regShiftCount (s.regs rm)) s.flags.c)
  | .adcReg rd rm =>
    let p := addWithCarry (s.regs rd) (s.regs rm) s.flags.c
    { s.write rd p.1 with flags := p.2 }
  | .sbcReg rd rm =>
    let p := addWithCarry (s.regs rd) (~~~(s.regs rm)) s.flags.c
    { s.write rd p.1 with flags := p.2 }
  | .rorReg rd rm => shiftDest s rd (ror (s.regs rd) (regShiftCount (s.regs rm)) s.flags.c)
  | .tstReg rn rm => { s with flags := nzFlags s.flags (s.regs rn &&& s.regs rm) }
  | .negReg rd rm => arith s rd 0 (s.regs rm) true
  | .cmpReg rn rm => compare s (s.regs rn) (s.regs rm) true
  | .cmnReg rn rm => compare s (s.regs rn) (s.regs rm) false
  | .orrReg rd rm => setNZ s rd (s.regs rd ||| s.regs rm)
  | .mulReg rd rm => setNZ s rd (s.regs rd * s.regs rm)
  | .bicReg rd rm => setNZ s rd (s.regs rd &&& ~~~(s.regs rm))
  | .mvnReg rd rm => setNZ s rd (~~~(s.regs rm))

/-- One modeled instruction advances the instruction address by two bytes. -/
def step (i : Instr) (s : State) : State :=
  { exec i s with pc := s.pc + 2 }

/-- Fail closed on unsupported encodings and misaligned instruction addresses.
Instruction fetch and the execution environment are caller assumptions. -/
def stepWord (w : Halfword) (s : State) : Option State :=
  if s.pc.getLsbD 0 then none
  else (decode w).map (fun i => step i s)

/-- Execute a supplied finite instruction sequence; reject at the first
unsupported instruction. A successful result is not a function return. -/
def runWords : List Halfword → State → Option State
  | [], s => some s
  | w :: ws, s => (stepWord w s).bind (runWords ws)

/-- Syntactic write footprint. No destination for NOP and flag-only tests. -/
def Instr.destination : Instr → Option Reg
  | .nop | .cmpImm .. | .cmpReg .. | .tstReg .. | .cmnReg .. => none
  | .movImm rd _ | .addImm rd _ | .subImm rd _
  | .movReg rd _ | .addReg rd .. | .subReg rd .. | .addImm3 rd .. | .subImm3 rd ..
  | .lslImm rd .. | .lsrImm rd .. | .asrImm rd ..
  | .andReg rd _ | .eorReg rd _ | .lslReg rd _ | .lsrReg rd _ | .asrReg rd _
  | .adcReg rd _ | .sbcReg rd _ | .rorReg rd _ | .negReg rd _ | .orrReg rd _
  | .mulReg rd _ | .bicReg rd _ | .mvnReg rd _ => some rd

end CortexM
