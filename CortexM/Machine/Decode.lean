import CortexM.Machine.State

/-!
Instructions and decoder for the 82 ARMv6-M and 225 ARMv7-M forms. A form that is UNDEFINED,
UNPREDICTABLE by its encoding, or outside the profile decodes to `none`.

All field arithmetic is on `Nat`, which the kernel evaluates with its fast integer operations, so
`decode p w1 w2 = some i` closes with `by decide +kernel`, and often with `rfl`, on concrete words.
-/
namespace CortexM.Machine

inductive Cond | eq | ne | cs | cc | mi | pl | vs | vc | hi | ls | ge | lt | gt | le | al
  deriving Repr, DecidableEq, Inhabited

inductive Sh | lsl | lsr | asr | ror | rrx
  deriving Repr, DecidableEq, Inhabited

/-- Second operand. -/
inductive Opnd where
  /-- Immediate, and the carry that a flag-setting logical instruction takes from it. -/
  | imm (v : Word) (c : Option Bool)
  | r (rm : Reg)
  /-- Shifted by a constant amount, 1 to 32. -/
  | sh (rm : Reg) (t : Sh) (n : Nat)
  deriving Repr, DecidableEq, Inhabited

inductive Alu | and | orr | eor | bic | orn | add | adc | sub | sbc | rsb
  deriving Repr, DecidableEq, Inhabited

/-- Addressing modes. Offsets are two's complement. -/
inductive Addr where
  | off (rn : Reg) (d : Word)
  | pre (rn : Reg) (d : Word)
  | post (rn : Reg) (d : Word)
  | idx (rn rm : Reg) (sh : Nat)
  /-- Relative to the PC operand rounded down to a multiple of 4. -/
  | lit (d : Word)
  deriving Repr, DecidableEq, Inhabited

inductive Un | rev | rev16 | revsh | rbit | clz
  deriving Repr, DecidableEq, Inhabited

/-- `sf` is the S bit. Shifts by a constant are `mov` with a shifted operand. -/
inductive Instr where
  /-- NOP, YIELD, WFE, WFI, SEV, DBG, DMB, DSB, ISB, PLD, PLI: no effect in this model. -/
  | nop
  | alu (op : Alu) (sf : Bool) (rd rn : Reg) (o : Opnd)
  | mov (sf : Bool) (rd : Reg) (o : Opnd)
  | mvn (sf : Bool) (rd : Reg) (o : Opnd)
  /-- TST, TEQ, CMN, CMP as `and`, `eor`, `add`, `sub` without a result. -/
  | test (op : Alu) (rn : Reg) (o : Opnd)
  /-- SP plus a multiple of 4. -/
  | addSp (d : Word)
  | adr (rd : Reg) (d : Word)
  | movt (rd : Reg) (v : Word)
  /-- `rd := rn` shifted by the low byte of `rm`. -/
  | shift (t : Sh) (sf : Bool) (rd rn rm : Reg)
  | un (op : Un) (rd rm : Reg)
  /-- SXTB, SXTH, UXTB, UXTH after a rotation right by `rot` bits. -/
  | ext (sg : Bool) (sz : Size) (rd rm : Reg) (rot : Nat)
  | mul (sf : Bool) (rd rn rm : Reg)
  /-- `ra + rn * rm`, or `ra - rn * rm`. -/
  | mla (sub : Bool) (rd rn rm ra : Reg)
  | mull (sg acc : Bool) (lo hi rn rm : Reg)
  | div (sg : Bool) (rd rn rm : Reg)
  /-- SSAT (to `n` bits) and USAT. The operand is LSL or ASR shifted. -/
  | sat (sg : Bool) (n : Nat) (rd : Reg) (o : Opnd)
  | bfx (sg : Bool) (rd rn : Reg) (lsb width : Nat)
  | bfi (rd rn : Reg) (lsb width : Nat)
  | bfc (rd : Reg) (lsb width : Nat)
  /-- `rt = 15` branches. -/
  | ldr (sz : Size) (sg : Bool) (rt : Reg) (a : Addr)
  | str (sz : Size) (rt : Reg) (a : Addr)
  | ldrd (rt rt2 : Reg) (a : Addr)
  | strd (rt rt2 : Reg) (a : Addr)
  /-- Registers in ascending order without PC, which `pc` adds at the end. `db`: decrement before. -/
  | ldm (rn : Reg) (wb db : Bool) (rs : List Reg) (pc : Bool)
  | stm (rn : Reg) (wb db : Bool) (rs : List Reg)
  | ldrex (sz : Size) (rt rn : Reg) (d : Word)
  | strex (sz : Size) (rd rt rn : Reg) (d : Word)
  | clrex
  /-- Target is the PC operand plus `d`. -/
  | b (c : Cond) (d : Word)
  | bl (d : Word)
  | bx (rm : Reg)
  | blx (rm : Reg)
  | movPc (rm : Reg)
  | addPc (rn rm : Reg)
  | cbz (nz : Bool) (rn : Reg) (d : Word)
  | tb (half : Bool) (rn rm : Reg)
  | it (st : BitVec 8)
  | svc (imm : Nat)
  | bkpt (imm : Nat)
  | udf (imm : Nat)
  | cps (disable i f : Bool)
  | mrs (rd : Reg) (sysm : Nat)
  | msr (rn : Reg) (sysm : Nat)
  deriving Repr, DecidableEq, Inhabited

/-! ### Fields -/

/-- `n` bits from bit `lo`. -/
def fld (w lo n : Nat) : Nat := (w >>> lo) % 2 ^ n
def bit (w i : Nat) : Bool := Nat.beq ((w >>> i) % 2) 1
def reg (n : Nat) : Reg := Fin.ofNat 16 n
def wd (n : Nat) : Word := BitVec.ofNat 32 n
/-- Two's complement of a magnitude. -/
def sgn (up : Bool) (n : Nat) : Word := bif up then wd n else wd (2 ^ 32 - n)
/-- Sign extension of an `n`-bit field. -/
def sx (n v : Nat) : Word := bif Nat.ble (2 ^ (n - 1)) v then wd (v + (2 ^ 32 - 2 ^ n)) else wd v
/-- SP or PC, which most 32-bit instructions refuse. -/
def bad (r : Nat) : Bool := Nat.beq r 13 || Nat.beq r 15
def shOf (n : Nat) : Sh := match n with | 0 => .lsl | 1 => .lsr | 2 => .asr | _ => .ror
def condOf (n : Nat) : Cond :=
  match n with
  | 0 => .eq | 1 => .ne | 2 => .cs | 3 => .cc | 4 => .mi | 5 => .pl | 6 => .vs | 7 => .vc
  | 8 => .hi | 9 => .ls | 10 => .ge | 11 => .lt | 12 => .gt | 13 => .le | _ => .al

def imm (n : Nat) : Opnd := .imm (wd n) none

/-- Immediate shift: 0 means none for LSL, 32 for LSR and ASR, RRX for ROR. -/
def shOpnd (rm ty n : Nat) : Opnd :=
  bif Nat.beq n 0 then
    match ty with
    | 0 => .r (reg rm) | 1 => .sh (reg rm) .lsr 32 | 2 => .sh (reg rm) .asr 32
    | _ => .sh (reg rm) .rrx 1
  else .sh (reg rm) (shOf ty) n

/-- Registers of a list mask, ascending. -/
def regsOf (m : Nat) : List Reg :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].filterMap fun i =>
    bif bit m i then some (reg i) else none

def guard (c : Bool) (i : Instr) : Option Instr := bif c then some i else none

/-! ### 16-bit encodings -/

def decodeDp16 (n : Nat) : Option Instr :=
  let d := reg (fld n 0 3); let m := reg (fld n 3 3)
  match fld n 6 4 with
  | 0 => some (.alu .and true d d (.r m))
  | 1 => some (.alu .eor true d d (.r m))
  | 2 => some (.shift .lsl true d d m)
  | 3 => some (.shift .lsr true d d m)
  | 4 => some (.shift .asr true d d m)
  | 5 => some (.alu .adc true d d (.r m))
  | 6 => some (.alu .sbc true d d (.r m))
  | 7 => some (.shift .ror true d d m)
  | 8 => some (.test .and d (.r m))
  | 9 => some (.alu .rsb true d m (imm 0))
  | 10 => some (.test .sub d (.r m))
  | 11 => some (.test .add d (.r m))
  | 12 => some (.alu .orr true d d (.r m))
  | 13 => some (.mul true d m d)
  | 14 => some (.alu .bic true d d (.r m))
  | _ => some (.mvn true d (.r m))

def decodeHi16 (p : Profile) (n : Nat) : Option Instr :=
  let dn := fld n 7 1 * 8 + fld n 0 3; let m := fld n 3 4
  match fld n 8 2 with
  | 0 => bif Nat.beq dn 15 then guard (!Nat.beq m 15) (.addPc 15 (reg m))
         else some (.alu .add false (reg dn) (reg dn) (.r (reg m)))
  | 1 => guard (!(Nat.blt dn 8 && Nat.blt m 8) && !Nat.beq dn 15 && !Nat.beq m 15)
           (.test .sub (reg dn) (.r (reg m)))
  | 2 => bif Nat.beq dn 15 then some (.movPc (reg m)) else some (.mov false (reg dn) (.r (reg m)))
  | _ => bif Nat.beq (fld n 0 3) 0 then
           bif bit n 7 then guard (!Nat.beq m 15) (.blx (reg m))
           else guard (!(p == .v6m && Nat.beq m 15)) (.bx (reg m))
         else none

def decodeMisc16 (p : Profile) (n : Nat) : Option Instr :=
  let v7 := p == .v7m
  let r := fld n 0 3
  let cb := guard v7 (.cbz (bit n 11) (reg r) (wd (fld n 9 1 * 64 + fld n 3 5 * 2)))
  let push := guard (!Nat.beq (fld n 0 9) 0)
    (.stm 13 true true (regsOf (fld n 0 8 + fld n 8 1 * 2 ^ 14)))
  let pop := guard (!Nat.beq (fld n 0 9) 0) (.ldm 13 true false (regsOf (fld n 0 8)) (bit n 8))
  match fld n 8 4 with
  | 0 => some (.addSp (sgn (!bit n 7) (fld n 0 7 * 4)))
  | 1 | 3 | 9 | 11 => cb
  | 2 => some (.ext (!bit n 7) (bif bit n 6 then .b else .h) (reg r) (reg (fld n 3 3)) 0)
  | 4 | 5 => push
  | 6 => guard (Nat.beq (fld n 5 3) 3 && Nat.beq (fld n 2 2) 0 && !Nat.beq (fld n 0 2) 0
            && (v7 || !bit n 0)) (.cps (bit n 4) (bit n 1) (bit n 0))
  | 10 =>
    match fld n 6 2 with
    | 0 => some (.un .rev (reg r) (reg (fld n 3 3)))
    | 1 => some (.un .rev16 (reg r) (reg (fld n 3 3)))
    | 3 => some (.un .revsh (reg r) (reg (fld n 3 3)))
    | _ => none
  | 12 | 13 => pop
  | 14 => some (.bkpt (fld n 0 8))
  | 15 =>
    bif Nat.beq (fld n 0 4) 0 then guard (Nat.ble (fld n 4 4) 4) .nop
    else
      let one := Nat.beq (fld n 0 4) 8 || Nat.beq (fld n 0 4) 4 || Nat.beq (fld n 0 4) 2
        || Nat.beq (fld n 0 4) 1
      guard (v7 && !Nat.beq (fld n 4 4) 15 && (!Nat.beq (fld n 4 4) 14 || one))
        (.it (BitVec.ofNat 8 (fld n 0 8)))
  | _ => none

def decode16 (p : Profile) (n : Nat) : Option Instr :=
  let d := reg (fld n 0 3); let rn := reg (fld n 3 3); let m := reg (fld n 6 3)
  let i5 := fld n 6 5; let r8 := reg (fld n 8 3); let i8 := fld n 0 8
  let hi := bit n 11
  match fld n 12 4 with
  | 0 => some (.mov true d (shOpnd (fld n 3 3) (bif hi then 1 else 0) i5))
  | 1 =>
    bif hi then
      match fld n 9 2 with
      | 0 => some (.alu .add true d rn (.r m))
      | 1 => some (.alu .sub true d rn (.r m))
      | 2 => some (.alu .add true d rn (imm (fld n 6 3)))
      | _ => some (.alu .sub true d rn (imm (fld n 6 3)))
    else some (.mov true d (shOpnd (fld n 3 3) 2 i5))
  | 2 => some (bif hi then .test .sub r8 (imm i8) else .mov true r8 (imm i8))
  | 3 => some (.alu (bif hi then .sub else .add) true r8 r8 (imm i8))
  | 4 =>
    bif hi then some (.ldr .w false r8 (.lit (wd (i8 * 4))))
    else bif bit n 10 then decodeHi16 p n else decodeDp16 n
  | 5 =>
    let a := Addr.idx rn m 0
    match fld n 9 3 with
    | 0 => some (.str .w d a) | 1 => some (.str .h d a) | 2 => some (.str .b d a)
    | 3 => some (.ldr .b true d a) | 4 => some (.ldr .w false d a) | 5 => some (.ldr .h false d a)
    | 6 => some (.ldr .b false d a) | _ => some (.ldr .h true d a)
  | 6 => let a := Addr.off rn (wd (i5 * 4)); some (bif hi then .ldr .w false d a else .str .w d a)
  | 7 => let a := Addr.off rn (wd i5); some (bif hi then .ldr .b false d a else .str .b d a)
  | 8 => let a := Addr.off rn (wd (i5 * 2)); some (bif hi then .ldr .h false d a else .str .h d a)
  | 9 => let a := Addr.off 13 (wd (i8 * 4)); some (bif hi then .ldr .w false r8 a else .str .w r8 a)
  | 10 => some (bif hi then .alu .add false r8 13 (imm (i8 * 4)) else .adr r8 (wd (i8 * 4)))
  | 11 => decodeMisc16 p n
  | 12 =>
    let inList := bit i8 (fld n 8 3)
    bif Nat.beq i8 0 then none
    else bif hi then some (.ldm r8 (!inList) false (regsOf i8) false)
    -- STM with a written-back base that is not the lowest register stores an UNKNOWN value.
    else guard (!inList || Nat.beq (i8 % 2 ^ fld n 8 3) 0) (.stm r8 true false (regsOf i8))
  | 13 =>
    match fld n 8 4 with
    | 14 => some (.udf i8)
    | 15 => some (.svc i8)
    | c => some (.b (condOf c) (sx 9 (i8 * 2)))
  | 14 => bif hi then none else some (.b .al (sx 12 (fld n 0 11 * 2)))
  | _ => none

/-! ### 32-bit encodings, `x` and `y` are the halfwords -/

/-- ThumbExpandImm with its carry. A zero byte in a repeated pattern is UNPREDICTABLE. -/
def expandImm (n : Nat) : Option Opnd :=
  let k := fld n 0 8
  match fld n 8 4 with
  | 0 => some (imm k)
  | 1 => bif Nat.beq k 0 then none else some (imm (k * 0x00010001))
  | 2 => bif Nat.beq k 0 then none else some (imm (k * 0x01000100))
  | 3 => bif Nat.beq k 0 then none else some (imm (k * 0x01010101))
  | _ =>
    let v := (128 + fld n 0 7) * 2 ^ (32 - fld n 7 5)
    some (.imm (wd v) (some (bit v 31)))

/-- ADD and SUB of an immediate, with the usual stack adjustment as `addSp`. -/
def addImm (sub sf : Bool) (d n v : Nat) (c : Option Bool) : Instr :=
  bif !sf && Nat.beq d 13 && Nat.beq n 13 && Nat.beq (v % 4) 0 then .addSp (sgn (!sub) v)
  else .alu (bif sub then .sub else .add) sf (reg d) (reg n) (.imm (wd v) c)

/-- AND, BIC, ORR, ... for the operand `o`. `spOk`: the operand is allowed when SP is written. -/
def decodeDp32 (op : Nat) (s : Bool) (n d : Nat) (o : Opnd) (spOk : Bool) : Option Instr :=
  let std (a : Alu) := guard (!bad d && !bad n) (.alu a s (reg d) (reg n) o)
  let addSub (sub : Bool) (t : Alu) :=
    bif Nat.beq d 15 then guard (s && !Nat.beq n 15) (.test t (reg n) o)
    else bif Nat.beq d 13 then
      guard (Nat.beq n 13 && spOk) (match o with
        | .imm v c => addImm sub s d n v.toNat c
        | o => .alu t s (reg d) (reg n) o)
    else guard (!Nat.beq n 15) (.alu t s (reg d) (reg n) o)
  let logic (a : Alu) :=
    bif Nat.beq d 15 then guard (s && !bad n) (.test a (reg n) o) else std a
  match op with
  | 0 => logic .and
  | 1 => std .bic
  | 2 => bif Nat.beq n 15 then guard (!bad d) (.mov s (reg d) o) else std .orr
  | 3 => bif Nat.beq n 15 then guard (!bad d) (.mvn s (reg d) o) else std .orn
  | 4 => logic .eor
  | 8 => addSub false .add
  | 10 => std .adc
  | 11 => std .sbc
  | 13 => addSub true .sub
  | 14 => std .rsb
  | _ => none

/-- Data processing with a shifted register. -/
def decodeShifted (x y : Nat) : Option Instr :=
  let s := bit x 4; let n := fld x 0 4; let d := fld y 8 4; let m := fld y 0 4
  let k := fld y 12 3 * 4 + fld y 6 2; let ty := fld y 4 2
  let o := shOpnd m ty k
  bif bit y 15 then none
  else bif Nat.beq (fld x 5 4) 2 && Nat.beq n 15 && Nat.beq k 0 && Nat.beq ty 0 && !s then
    -- MOV.W register: one of the two may be SP
    guard (!Nat.beq d 15 && !Nat.beq m 15 && !(Nat.beq d 13 && Nat.beq m 13)) (.mov false (reg d) o)
  else bif bad m then none
  else decodeDp32 (fld x 5 4) s n d o (Nat.beq ty 0 && Nat.ble k 3)

/-- Data processing with a plain immediate: ADDW, MOVW, saturation, bit fields. -/
def decodePlain (x y : Nat) : Option Instr :=
  let n := fld x 0 4; let d := fld y 8 4
  let i12 := fld x 10 1 * 2048 + fld y 12 3 * 256 + fld y 0 8
  let lsb := fld y 12 3 * 4 + fld y 6 2; let w := fld y 0 5
  let two := !bit x 10 && !bit y 5 && !bad d
  let o : Opnd := bif bit x 5 then .sh (reg n) .asr lsb else shOpnd n 0 lsb
  let addw (sub : Bool) :=
    bif Nat.beq n 15 then guard (!bad d) (.adr (reg d) (sgn (!sub) i12))
    else guard (!Nat.beq d 15 && (!Nat.beq d 13 || Nat.beq n 13)) (addImm sub false d n i12 none)
  match fld x 4 5 with
  | 0 => addw false
  | 10 => addw true
  | 4 => guard (!bad d) (.mov false (reg d) (imm (n * 4096 + i12)))
  | 12 => guard (!bad d) (.movt (reg d) (wd (n * 4096 + i12)))
  | 16 => guard (two && !bad n) (.sat true (w + 1) (reg d) o)
  | 18 => guard (two && !bad n && !Nat.beq lsb 0) (.sat true (w + 1) (reg d) o)
  | 24 => guard (two && !bad n) (.sat false w (reg d) o)
  | 26 => guard (two && !bad n && !Nat.beq lsb 0) (.sat false w (reg d) o)
  | 20 => guard (two && !bad n && Nat.ble (lsb + w) 31) (.bfx true (reg d) (reg n) lsb (w + 1))
  | 28 => guard (two && !bad n && Nat.ble (lsb + w) 31) (.bfx false (reg d) (reg n) lsb (w + 1))
  | 22 => guard (two && !Nat.beq n 13 && Nat.ble lsb w)
            (bif Nat.beq n 15 then .bfc (reg d) lsb (w + 1 - lsb)
             else .bfi (reg d) (reg n) lsb (w + 1 - lsb))
  | _ => none

/-- Special registers of MRS and MSR. -/
def sysmOk (p : Profile) (k : Nat) : Bool :=
  (Nat.ble k 9 && !Nat.beq k 4) || Nat.beq k 16 || Nat.beq k 20
    || (p == .v7m && (Nat.beq k 17 || Nat.beq k 18 || Nat.beq k 19))

/-- The 32-bit instructions that ARMv6-M also has, except BL. -/
def decodeSys (p : Profile) (x y : Nat) : Option Instr :=
  bif Nat.beq x 0xF3BF then
    guard (Nat.beq (y / 16) 0x8F4 || Nat.beq (y / 16) 0x8F5 || Nat.beq (y / 16) 0x8F6) .nop
  else bif Nat.beq x 0xF3EF then
    guard (Nat.beq (fld y 12 4) 8 && !bad (fld y 8 4) && sysmOk p (fld y 0 8))
      (.mrs (reg (fld y 8 4)) (fld y 0 8))
  else bif Nat.beq (x / 16) 0xF38 then
    guard (Nat.beq (fld y 8 8) 0x88 && !bad (fld x 0 4) && sysmOk p (fld y 0 8))
      (.msr (reg (fld x 0 4)) (fld y 0 8))
  else none

/-- Offset of BL and B.W. -/
def longOff (x y : Nat) : Word :=
  let s := fld x 10 1
  let i1 := bif Nat.beq (fld y 13 1) s then 1 else 0
  let i2 := bif Nat.beq (fld y 11 1) s then 1 else 0
  sx 25 (s * 2 ^ 24 + i1 * 2 ^ 23 + i2 * 2 ^ 22 + fld x 0 10 * 2 ^ 12 + fld y 0 11 * 2)

/-- Second halfword has bit 15 set. -/
def decodeBranch (p : Profile) (x y : Nat) : Option Instr :=
  match bit y 14, bit y 12 with
  | true, true => some (.bl (longOff x y))
  | true, false => none
  | false, true => guard (p == .v7m) (.b .al (longOff x y))
  | false, false =>
    bif Nat.blt (fld x 6 4) 14 then
      guard (p == .v7m) (.b (condOf (fld x 6 4)) (sx 21 (fld x 10 1 * 2 ^ 20 + fld y 11 1 * 2 ^ 19
        + fld y 13 1 * 2 ^ 18 + fld x 0 6 * 2 ^ 12 + fld y 0 11 * 2)))
    else bif p == .v7m && Nat.beq x 0xF3AF && Nat.beq (fld y 8 8) 0x80 then
      guard (Nat.ble (fld y 0 8) 4 || Nat.beq (fld y 4 4) 15) .nop
    else bif p == .v7m && Nat.beq x 0xF3BF && Nat.beq y 0x8F2F then some .clrex
    else bif p == .v7m && Nat.beq (x / 16) 0xF7F && Nat.beq (fld y 12 4) 10 then
      some (.udf (fld x 0 4 * 4096 + fld y 0 12))
    else decodeSys p x y

/-- Load and store multiple. -/
def decodeMulti (x y : Nat) : Option Instr :=
  let n := fld x 0 4; let wb := bit x 5; let db := bit x 8
  let rs := regsOf (y % 2 ^ 15)
  let ok := (bit x 8 != bit x 7) && !Nat.beq n 15 && !bit y 13 && !(wb && bit y n)
    && Nat.ble 2 (rs.length + fld y 15 1)
  bif bit x 4 then guard (ok && !(bit y 15 && bit y 14)) (.ldm (reg n) wb db rs (bit y 15))
  else guard (ok && !bit y 15) (.stm (reg n) wb db rs)

/-- Doubleword, exclusive and table branch. -/
def decodeDual (x y : Nat) : Option Instr :=
  let n := fld x 0 4; let t := fld y 12 4; let t2 := fld y 8 4
  let pre := bit x 8; let up := bit x 7; let wb := bit x 5; let load := bit x 4
  let i := fld y 0 8 * 4
  bif pre || wb then
    let a : Addr := bif Nat.beq n 15 then .lit (sgn up i)
      else bif !pre then .post (reg n) (sgn up i)
      else bif wb then .pre (reg n) (sgn up i) else .off (reg n) (sgn up i)
    let ok := !bad t && !bad t2 && !(wb && (Nat.beq n t || Nat.beq n t2 || Nat.beq n 15))
    bif load then guard (ok && !Nat.beq t t2) (.ldrd (reg t) (reg t2) a)
    else guard (ok && !Nat.beq n 15) (.strd (reg t) (reg t2) a)
  else bif !up then
    bif load then guard (Nat.beq t2 15 && !bad t && !Nat.beq n 15) (.ldrex .w (reg t) (reg n) (wd i))
    else guard (!bad t2 && !bad t && !Nat.beq n 15 && !Nat.beq t2 n && !Nat.beq t2 t)
      (.strex .w (reg t2) (reg t) (reg n) (wd i))
  else
    let d := fld y 0 4
    let exOk := Nat.beq t2 15 && !bad t && !Nat.beq n 15
    let sz : Size := bif bit y 4 then .h else .b
    match fld y 5 3 with
    | 0 => guard (load && Nat.beq (fld y 8 8) 0xF0 && !Nat.beq n 13 && !bad d)
             (.tb (bit y 4) (reg n) (reg d))
    | 2 => bif load then guard (exOk && Nat.beq d 15) (.ldrex sz (reg t) (reg n) 0)
           else guard (exOk && !bad d && !Nat.beq d n && !Nat.beq d t)
             (.strex sz (reg d) (reg t) (reg n) 0)
    | _ => none

/-- Addressing mode of a single load or store, and whether it is an unprivileged (T) form. -/
def decodeAddr (x y : Nat) : Option (Addr × Bool) :=
  let n := fld x 0 4; let i8 := fld y 0 8
  bif Nat.beq n 15 then some (.lit (sgn (bit x 7) (fld y 0 12)), false)
  else bif bit x 7 then some (.off (reg n) (wd (fld y 0 12)), false)
  else bif bit y 11 then
    match bit y 10, bit y 9, bit y 8 with
    | true, true, false => some (.off (reg n) (wd i8), true)
    | true, false, false => some (.off (reg n) (sgn false i8), false)
    | true, u, true => some (.pre (reg n) (sgn u i8), false)
    | false, u, true => some (.post (reg n) (sgn u i8), false)
    | false, _, false => none
  else bif Nat.beq (fld y 6 5) 0 && !bad (fld y 0 4) then
    some (.idx (reg n) (reg (fld y 0 4)) (fld y 4 2), false)
  else none

def Addr.isWb : Addr → Bool
  | .pre .. | .post .. => true
  | _ => false

def decodeSingle (x y : Nat) : Option Instr :=
  let n := fld x 0 4; let t := fld y 12 4; let sg := bit x 8
  let szn := fld x 5 2
  let sz : Size := match szn with | 0 => .b | 1 => .h | _ => .w
  match decodeAddr x y with
  | none => none
  | some (a, unpriv) =>
    let wbOk := !(a.isWb && Nat.beq n t)
    bif Nat.beq szn 3 || (Nat.beq szn 2 && sg) then none
    else bif bit x 4 then
      bif Nat.beq szn 2 then
        guard (wbOk && !(unpriv && bad t)) (.ldr .w false (reg t) a)
      else bif Nat.beq t 15 then guard (Nat.beq szn 0 && !a.isWb && !unpriv) .nop  -- PLD, PLI
      else guard (wbOk && !Nat.beq t 13) (.ldr sz sg (reg t) a)
    else guard (!sg && !Nat.beq n 15 && wbOk && !Nat.beq t 15
      && !(Nat.beq t 13 && (unpriv || !Nat.beq szn 2))) (.str sz (reg t) a)

/-- Shift by register, extension, bit reversal. -/
def decodeReg (x y : Nat) : Option Instr :=
  let n := fld x 0 4; let d := fld y 8 4; let m := fld y 0 4; let o := fld y 4 4
  let ok := Nat.beq (fld y 12 4) 15 && !bad d && !bad m
  bif !bit x 7 then
    bif Nat.beq o 0 then
      guard (ok && !bad n) (.shift (shOf (fld x 5 2)) (bit x 4) (reg d) (reg n) (reg m))
    else guard (ok && Nat.beq (fld y 6 2) 2 && Nat.beq n 15 && !bit x 5)
      (.ext (!bit x 4) (bif bit x 6 then .b else .h) (reg d) (reg m) (fld y 4 2 * 8))
  else
    let ok := ok && Nat.beq n m
    match fld x 4 3, o with
    | 1, 8 => guard ok (.un .rev (reg d) (reg m))
    | 1, 9 => guard ok (.un .rev16 (reg d) (reg m))
    | 1, 10 => guard ok (.un .rbit (reg d) (reg m))
    | 1, 11 => guard ok (.un .revsh (reg d) (reg m))
    | 3, 8 => guard ok (.un .clz (reg d) (reg m))
    | _, _ => none

def decodeMul (x y : Nat) : Option Instr :=
  let n := fld x 0 4; let a := fld y 12 4; let d := fld y 8 4; let m := fld y 0 4
  let o := fld y 4 4
  let ok := !bad n && !bad m && !bad d
  let long (sg acc : Bool) := guard (ok && Nat.beq o 0 && !bad a && !Nat.beq a d)
    (.mull sg acc (reg a) (reg d) (reg n) (reg m))
  let div (sg : Bool) := guard (ok && Nat.beq o 15 && Nat.beq a 15) (.div sg (reg d) (reg n) (reg m))
  match fld x 4 4 with
  | 0 =>
    match o with
    | 0 => bif Nat.beq a 15 then guard ok (.mul false (reg d) (reg n) (reg m))
           else guard (ok && !Nat.beq a 13) (.mla false (reg d) (reg n) (reg m) (reg a))
    | 1 => guard (ok && !bad a) (.mla true (reg d) (reg n) (reg m) (reg a))
    | _ => none
  | 8 => long true false
  | 9 => div true
  | 10 => long false false
  | 11 => div false
  | 12 => long true true
  | 14 => long false true
  | _ => none

def decode32 (p : Profile) (x y : Nat) : Option Instr :=
  let v7 := p == .v7m
  match fld x 9 4 with  -- first halfword is 111 and these four bits, then nine more
  | 4 => bif !v7 then none else bif bit x 6 then decodeDual x y else decodeMulti x y
  | 5 => bif v7 then decodeShifted x y else none
  | 8 | 10 =>
    bif bit y 15 then decodeBranch p x y
    else bif v7 then
      match expandImm (fld x 10 1 * 2048 + fld y 12 3 * 256 + fld y 0 8) with
      | none => none
      | some o => decodeDp32 (fld x 5 4) (bit x 4) (fld x 0 4) (fld y 8 4) o true
    else none
  | 9 | 11 =>
    bif bit y 15 then decodeBranch p x y else bif v7 then decodePlain x y else none
  | 12 => bif v7 then decodeSingle x y else none
  | 13 => bif !v7 then none else bif bit x 8 then decodeMul x y else decodeReg x y
  | _ => none

/-- First halfword of a 32-bit instruction. -/
def isWide (w : BitVec 16) : Bool := Nat.ble 0xE800 w.toNat

/-- `w2` is ignored for a 16-bit instruction. -/
def decode (p : Profile) (w1 w2 : BitVec 16) : Option Instr :=
  bif isWide w1 then decode32 p w1.toNat w2.toNat else decode16 p w1.toNat

example : decode .v7m 0x1888 0 = some (.alu .add true 0 1 (.r 2)) := rfl
example : decode .v7m 0xE92D 0x43F0 = some (.stm 13 true true [4, 5, 6, 7, 8, 9, 14]) := rfl
example : decode .v7m 0xF04F 0x4000 = some (.mov false 0 (.imm 0x80000000 (some true))) := rfl
example : decode .v6m 0xF04F 0x4000 = none := rfl
example : decode .v7m 0xF7FF 0xFFFE = some (.bl 0xFFFFFFFC) := by decide +kernel

end CortexM.Machine
