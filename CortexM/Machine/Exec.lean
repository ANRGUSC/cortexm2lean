import CortexM.Machine.Decode

/-!
Execution: one instruction, IT blocks, fetch, exceptions, and a fuelled run.
-/
namespace CortexM.Machine

/-! ### Arithmetic -/

def Cond.holds (c : Cond) (f : Flags) : Bool :=
  match c with
  | .eq => f.z | .ne => !f.z
  | .cs => f.c | .cc => !f.c
  | .mi => f.n | .pl => !f.n
  | .vs => f.v | .vc => !f.v
  | .hi => f.c && !f.z | .ls => !f.c || f.z
  | .ge => f.n == f.v | .lt => f.n != f.v
  | .gt => !f.z && f.n == f.v | .le => f.z || f.n != f.v
  | .al => true

/-- Flags of `a + b` with result `r`. -/
def addFlags (a b : Word) (cin : Bool) (r : Word) : Flags :=
  { n := r.msb, z := r == 0, c := decide (2 ^ 32 ≤ a.toNat + b.toNat + cin.toNat)
    v := a.msb == b.msb && r.msb != a.msb }

/-- Flags of `a - b` with result `r`. Carry means no borrow. -/
def subFlags (a b r : Word) : Flags :=
  { n := r.msb, z := r == 0, c := decide (b ≤ a), v := a.msb != b.msb && r.msb != a.msb }

/-- Flags of `a - b - !cin` with result `r`. -/
def sbcFlags (a b : Word) (cin : Bool) (r : Word) : Flags :=
  { n := r.msb, z := r == 0, c := decide (b.toNat + (!cin).toNat ≤ a.toNat)
    v := a.msb != b.msb && r.msb != a.msb }

/-- N and Z from the result, C as given, V unchanged. -/
def logicFlags (f : Flags) (c : Bool) (r : Word) : Flags :=
  { n := r.msb, z := r == 0, c := c, v := f.v }

/-- Shift by `n`, any size. `cin` is only used by RRX. -/
def Sh.val (t : Sh) (x : Word) (n : Nat) (cin : Bool) : Word :=
  match t with
  | .lsl => x <<< n
  | .lsr => x >>> n
  | .asr => x.sshiftRight n
  | .ror => x.rotateRight (n % 32)
  | .rrx => BitVec.ofBool cin ++ x.extractLsb' 1 31

/-- Carry out of a shift by `n`, unchanged for 0. -/
def Sh.carry (t : Sh) (x : Word) (n : Nat) (cin : Bool) : Bool :=
  if n = 0 then cin else
  match t with
  | .lsl => decide (n ≤ 32) && x.getLsbD (32 - n)
  | .lsr => x.getLsbD (n - 1)
  | .asr => if n ≤ 32 then x.getLsbD (n - 1) else x.msb
  | .ror => x.getLsbD ((n - 1) % 32)
  | .rrx => x.getLsbD 0

def Opnd.val (o : Opnd) (s : State) : Word :=
  match o with
  | .imm v _ => v
  | .r rm => s.get rm
  | .sh rm t n => t.val (s.get rm) n s.f.c

def Opnd.carry (o : Opnd) (s : State) : Bool :=
  match o with
  | .imm _ (some c) => c
  | .imm _ none => s.f.c
  | .r _ => s.f.c
  | .sh rm t n => t.carry (s.get rm) n s.f.c

def Alu.val (op : Alu) (a b : Word) (cin : Bool) : Word :=
  match op with
  | .and => a &&& b
  | .orr => a ||| b
  | .eor => a ^^^ b
  | .bic => a &&& ~~~b
  | .orn => a ||| ~~~b
  | .add => a + b
  | .adc => a + b + (BitVec.ofBool cin).setWidth 32
  | .sub => a - b
  | .sbc => a - b - (BitVec.ofBool (!cin)).setWidth 32
  | .rsb => b - a

/-- `sc` is the carry of the second operand, for the logical operations. -/
def Alu.flags (op : Alu) (f : Flags) (a b : Word) (sc : Bool) : Flags :=
  match op with
  | .add => addFlags a b false (a + b)
  | .adc => addFlags a b f.c (Alu.val .adc a b f.c)
  | .sub => subFlags a b (a - b)
  | .sbc => sbcFlags a b f.c (Alu.val .sbc a b f.c)
  | .rsb => subFlags b a (b - a)
  | op => logicFlags f sc (op.val a b f.c)

def Un.val (op : Un) (x : Word) : Word :=
  match op with
  | .rev => x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8
  | .rev16 => x.extractLsb' 16 8 ++ x.extractLsb' 24 8 ++ x.extractLsb' 0 8 ++ x.extractLsb' 8 8
  | .revsh => (x.extractLsb' 0 8 ++ x.extractLsb' 8 8).signExtend 32
  | .rbit => x.reverse
  | .clz => x.clz

/-- Sign extension of the low `sz.bytes` bytes. -/
def Size.sext (sz : Size) (v : Word) : Word :=
  match sz with
  | .b => (v.setWidth 8).signExtend 32
  | .h => (v.setWidth 16).signExtend 32
  | .w => v

/-- Clamp to `lo..hi` and whether that changed the value. -/
def clamp (lo hi x : Int) : Word × Bool :=
  if x < lo then (BitVec.ofInt 32 lo, true)
  else if hi < x then (BitVec.ofInt 32 hi, true)
  else (BitVec.ofInt 32 x, false)

def satVal (sg : Bool) (n : Nat) (x : Word) : Word × Bool :=
  if sg then clamp (-(2 ^ (n - 1) : Nat)) ((2 ^ (n - 1) : Nat) - 1) x.toInt
  else clamp 0 ((2 ^ n : Nat) - 1) x.toInt

/-- Ones in bits `lsb .. lsb + width - 1`. -/
def fieldMask (lsb width : Nat) : Word := BitVec.ofNat 32 ((2 ^ width - 1) * 2 ^ lsb)

/-- Bit field, `width` at least 1. -/
def bfxVal (sg : Bool) (x : Word) (lsb width : Nat) : Word :=
  if sg then (x <<< (32 - lsb - width)).sshiftRight (32 - width)
  else (x >>> lsb) &&& fieldMask 0 width

/-! ### State helpers -/

/-- Register write. SP keeps bits 1:0 clear. -/
def State.wr (s : State) (i : Reg) (v : Word) : State :=
  s.setR i (if i = 13 then v &&& 0xFFFFFFFC#32 else v)

/-- The PC operand rounded down to a multiple of 4. -/
def State.pcA (s : State) : Word := (s.pc + 4) &&& 0xFFFFFFFC#32

def Addr.ea (a : Addr) (s : State) : Word :=
  match a with
  | .off rn d => s.get rn + d
  | .pre rn d => s.get rn + d
  | .post rn _ => s.get rn
  | .idx rn rm n => s.get rn + (s.get rm <<< n)
  | .lit d => s.pcA + d

def Addr.isLit : Addr → Bool
  | .lit _ => true
  | _ => false

/-- Base register write-back into `t`, computed from the state `s` before the access. -/
def Addr.wb (a : Addr) (s t : State) : State :=
  match a with
  | .pre rn d => t.wr rn (s.r rn + d)
  | .post rn d => t.wr rn (s.r rn + d)
  | _ => t

/-- Consecutive aligned word loads into registers. -/
def State.loadRegs (cfg : Config) (s : State) (a : Word) : List Reg → Except Fault State
  | [] => .ok s
  | i :: is =>
    match s.load cfg true .w a with
    | .error k => .error k
    | .ok (v, t) => State.loadRegs cfg (t.setR i v) (a + 4) is

/-- Consecutive aligned word stores. -/
def State.storeWords (cfg : Config) (s : State) (a : Word) : List Word → Except Fault State
  | [] => .ok s
  | v :: vs =>
    match s.store cfg true .w a v with
    | .error k => .error k
    | .ok t => State.storeWords cfg t (a + 4) vs

/-! ### System state -/

def State.privileged (s : State) : Bool := s.sys.ipsr != 0 || !s.sys.npriv

/-- Current priority: active exceptions and the three masks. 256 in unmasked Thread mode. -/
def Sys.execPrio (cfg : Config) (y : Sys) : Int :=
  let a := y.active.foldl (fun p n => min p (cfg.prio n)) 256
  let b := if y.basepri = 0 then a else min a y.basepri.toNat
  let c := if y.primask then min b 0 else b
  if y.faultmask then min c (-1) else c

/-- xPSR as stacked, bit 9 = `pad`. The T bit is 1. -/
def State.xpsr (s : State) (pad : Bool) : Word :=
  BitVec.ofBool s.f.n ++ BitVec.ofBool s.f.z ++ BitVec.ofBool s.f.c ++ BitVec.ofBool s.f.v
    ++ BitVec.ofBool s.q ++ s.it.extractLsb' 0 2 ++ 0b100000000#9 ++ s.it.extractLsb' 2 6
    ++ BitVec.ofBool pad ++ BitVec.ofNat 9 s.sys.ipsr

def flagsOf (w : Word) : Flags :=
  { n := w.getLsbD 31, z := w.getLsbD 30, c := w.getLsbD 29, v := w.getLsbD 28 }

def State.msp (s : State) : Word := if s.sys.spsel then s.sys.spOther else s.r 13
def State.psp (s : State) : Word := if s.sys.spsel then s.r 13 else s.sys.spOther

def mrsVal (s : State) (k : Nat) : Word :=
  if k < 8 then
    (if k < 4 then s.xpsr false &&& 0xF8000000#32 else 0) |||
      (if k % 2 = 1 then BitVec.ofNat 32 s.sys.ipsr else 0)
  else if k = 20 then (BitVec.ofBool s.sys.spsel ++ BitVec.ofBool s.sys.npriv).setWidth 32
  else if s.privileged = false then 0
  else match k with
    | 8 => s.msp
    | 9 => s.psp
    | 16 => (BitVec.ofBool s.sys.primask).setWidth 32
    | 19 => (BitVec.ofBool s.sys.faultmask).setWidth 32
    | _ => s.sys.basepri.setWidth 32

/-- Select the Thread mode stack pointer. -/
def State.selSp (s : State) (psp : Bool) : State :=
  if psp = s.sys.spsel then s
  else { s with r := upd s.r 13 s.sys.spOther, sys := { s.sys with spOther := s.r 13, spsel := psp } }

def msrExec (cfg : Config) (s : State) (k : Nat) (v : Word) : State :=
  if k < 8 then
    if k < 4 then
      { s with f := flagsOf v, q := if cfg.profile = .v7m then v.getLsbD 27 else s.q }
    else s
  else if s.privileged = false then s
  else match k with
    | 8 =>
      if s.sys.spsel then { s with sys := { s.sys with spOther := v &&& 0xFFFFFFFC#32 } }
      else s.wr 13 v
    | 9 =>
      if s.sys.spsel then s.wr 13 v
      else { s with sys := { s.sys with spOther := v &&& 0xFFFFFFFC#32 } }
    | 16 => { s with sys := { s.sys with primask := v.getLsbD 0 } }
    | 17 => { s with sys := { s.sys with basepri := v.setWidth 8 &&& cfg.prioMask } }
    | 18 =>
      let n := v.setWidth 8 &&& cfg.prioMask
      if n ≠ 0 ∧ (n < s.sys.basepri ∨ s.sys.basepri = 0) then
        { s with sys := { s.sys with basepri := n } }
      else s
    | 19 =>
      -- Setting it needs a priority below that of HardFault, clearing does not.
      if v.getLsbD 0 = false ∨ -1 < s.sys.execPrio cfg then
        { s with sys := { s.sys with faultmask := v.getLsbD 0 } }
      else s
    | _ =>  -- CONTROL. ARMv6-M is taken without its Unprivileged Extension.
      let t := if s.sys.ipsr = 0 then s.selSp (v.getLsbD 1) else s
      if cfg.profile = .v7m then { t with sys := { t.sys with npriv := v.getLsbD 0 } } else t

def cpsExec (cfg : Config) (s : State) (disable i f : Bool) : State :=
  if s.privileged = false then s else
  let fOk := f && (!disable || decide (-1 < s.sys.execPrio cfg))
  { s with sys := { s.sys with
      primask := if i then disable else s.sys.primask
      faultmask := if fOk then disable else s.sys.faultmask } }

/-! ### Exceptions -/

/-- Exception entry: push the 8-word frame, switch to Handler mode, go to the vector. No check of
priorities. R0-R3 and R12, which the architecture leaves UNKNOWN, keep their values. -/
def enterException (cfg : Config) (n : Nat) (s : State) : Result :=
  let pad := (cfg.stkAlign || cfg.profile == .v6m) && (s.r 13).getLsbD 2
  let fp := s.r 13 - (if pad then 36 else 32)
  match s.storeWords cfg fp
      [s.r 0, s.r 1, s.r 2, s.r 3, s.r 12, s.r 14, s.pc, s.xpsr pad] with
  | .error k => .fault k
  | .ok t =>
    match t.load cfg true .w (s.sys.vtor + BitVec.ofNat 32 (4 * n)) with
    | .error k => .fault k
    | .ok (vec, t) =>
      if vec.getLsbD 0 = false then .fault .invalidState else
      let ret := if s.sys.ipsr ≠ 0 then 0xFFFFFFF1#32
        else if s.sys.spsel then 0xFFFFFFFD#32 else 0xFFFFFFF9#32
      .next { t with
        r := upd (upd t.r 14 ret) 13 (if s.sys.spsel then s.sys.spOther else fp)
        pc := vec &&& 0xFFFFFFFE#32
        it := 0
        excl := none
        trace := t.trace ++ [.exc n]
        sys := { t.sys with
          ipsr := n, active := n :: s.sys.active, spsel := false
          spOther := if s.sys.spsel then fp else s.sys.spOther } }

/-- Whether exception `n` may preempt now. -/
def canTake (cfg : Config) (n : Nat) (s : State) : Bool := decide (cfg.prio n < s.sys.execPrio cfg)

/-- External event at an instruction boundary: exception `n` if priorities and masks permit. -/
def takeException (cfg : Config) (n : Nat) (s : State) : Option Result :=
  if canTake cfg n s then some (enterException cfg n s) else none

/-- Exception return with EXC_RETURN value `v` in Handler mode. -/
def exceptionReturn (cfg : Config) (v : Word) (s : State) : Result :=
  let rest := s.sys.active.tail
  let psp := v == 0xFFFFFFFD#32
  let nested := v == 0xFFFFFFF1#32
  if ¬ (psp || nested || v == 0xFFFFFFF9#32) ∨ nested = rest.isEmpty
      ∨ s.sys.active.head? ≠ some s.sys.ipsr then .fault .invalidPc else
  let fp := if psp then s.sys.spOther else s.r 13
  match s.loadRegs cfg fp [0, 1, 2, 3, 12, 14] with
  | .error k => .fault k
  | .ok t =>
    match t.load cfg true .w (fp + 24) with
    | .error k => .fault k
    | .ok (pc, t) =>
      match t.load cfg true .w (fp + 28) with
      | .error k => .fault k
      | .ok (x, t) =>
        if pc.getLsbD 0 then .fault .unpredictable
        else if x.getLsbD 24 = false then .fault .invalidState
        else if (x.extractLsb' 0 9).toNat ≠ rest.headD 0 then .fault .invalidPc
        else
        let pad := (cfg.stkAlign || cfg.profile == .v6m) && x.getLsbD 9
        let sp := (fp + 32) ||| (if pad then 4 else 0)
        .next { t with
          r := upd t.r 13 sp
          pc := pc
          f := flagsOf x
          q := x.getLsbD 27
          it := x.extractLsb' 10 6 ++ x.extractLsb' 25 2
          excl := none
          sys := { t.sys with
            ipsr := rest.headD 0, active := rest, spsel := psp
            spOther := if psp then s.r 13 else s.sys.spOther
            faultmask := s.sys.ipsr == 2 && s.sys.faultmask } }

/-- Branch with a new PC whose bit 0 is the T bit: BX, BLX, and loads of the PC. -/
def bxTo (cfg : Config) (v : Word) (s : State) : Result :=
  if s.sys.ipsr ≠ 0 ∧ 0xF0000000#32 ≤ v then exceptionReturn cfg v s
  else if v.getLsbD 0 then .next { s with pc := v &&& 0xFFFFFFFE#32 }
  else .fault .invalidState

/-! ### One instruction -/

/-- Go on at the next instruction. -/
@[simp] def State.adv (s : State) (len : Word) : Result := .next { s with pc := s.pc + len }

/-- Effect of an instruction that condition codes let through. `s.pc` is its address, `len` its
size. ITSTATE has already moved on. -/
def exec (cfg : Config) (i : Instr) (len : Word) (s : State) : Result :=
  match i with
  | .nop => s.adv len
  | .alu op sf rd rn o =>
    let a := s.get rn
    let b := o.val s
    State.adv { s.wr rd (op.val a b s.f.c) with
      f := if sf then op.flags s.f a b (o.carry s) else s.f } len
  | .mov sf rd o =>
    State.adv { s.wr rd (o.val s) with
      f := if sf then logicFlags s.f (o.carry s) (o.val s) else s.f } len
  | .mvn sf rd o =>
    State.adv { s.wr rd (~~~ o.val s) with
      f := if sf then logicFlags s.f (o.carry s) (~~~ o.val s) else s.f } len
  | .test op rn o =>
    State.adv { s with f := op.flags s.f (s.get rn) (o.val s) (o.carry s) } len
  | .addSp d => (s.setR 13 (s.r 13 + d)).adv len
  | .adr rd d => (s.setR rd (s.pcA + d)).adv len
  | .movt rd v => (s.setR rd ((s.r rd &&& 0xFFFF#32) ||| (v <<< 16))).adv len
  | .shift t sf rd rn rm =>
    let n := (s.r rm).toNat % 256
    let v := t.val (s.r rn) n s.f.c
    State.adv { s.setR rd v with
      f := if sf then logicFlags s.f (t.carry (s.r rn) n s.f.c) v else s.f } len
  | .un op rd rm => (s.setR rd (op.val (s.r rm))).adv len
  | .ext sg sz rd rm rot =>
    let x := (s.r rm).rotateRight rot
    (s.setR rd (if sg then sz.sext x else sz.trunc x)).adv len
  | .mul sf rd rn rm =>
    let v := s.r rn * s.r rm
    State.adv { s.setR rd v with f := if sf then logicFlags s.f s.f.c v else s.f } len
  | .mla sub rd rn rm ra =>
    let p := s.r rn * s.r rm
    (s.setR rd (if sub then s.r ra - p else s.r ra + p)).adv len
  | .mull sg acc lo hi rn rm =>
    let p : BitVec 64 := if sg then (s.r rn).signExtend 64 * (s.r rm).signExtend 64
      else (s.r rn).setWidth 64 * (s.r rm).setWidth 64
    let v := if acc then p + (s.r hi ++ s.r lo) else p
    ((s.setR lo (v.extractLsb' 0 32)).setR hi (v.extractLsb' 32 32)).adv len
  | .div sg rd rn rm =>
    if cfg.divTrap = true ∧ s.r rm = 0 then .fault .divByZero
    else (s.setR rd (if sg then (s.r rn).sdiv (s.r rm) else s.r rn / s.r rm)).adv len
  | .sat sg n rd o =>
    let p := satVal sg n (o.val s)
    State.adv { s.setR rd p.1 with q := s.q || p.2 } len
  | .bfx sg rd rn lsb width => (s.setR rd (bfxVal sg (s.r rn) lsb width)).adv len
  | .bfi rd rn lsb width =>
    let m := fieldMask lsb width
    (s.setR rd ((s.r rd &&& ~~~m) ||| ((s.r rn <<< lsb) &&& m))).adv len
  | .bfc rd lsb width => (s.setR rd (s.r rd &&& ~~~ fieldMask lsb width)).adv len
  | .ldr sz sg rt a =>
    match s.load cfg cfg.strict sz (a.ea s) with
    | .error k => .fault k
    | .ok (v, t) =>
      if rt = 15 then
        if (a.ea s).toNat % 4 = 0 then bxTo cfg v (a.wb s t) else .fault .unpredictable
      else ((a.wb s t).wr rt (if sg then sz.sext v else v)).adv len
  | .str sz rt a =>
    match s.store cfg cfg.strict sz (a.ea s) (s.r rt) with
    | .error k => .fault k
    | .ok t => (a.wb s t).adv len
  | .ldrd rt rt2 a =>
    -- The literal form needs a word-aligned instruction address.
    if a.isLit = true ∧ s.pc.getLsbD 1 = true then .fault .unpredictable else
    match s.loadRegs cfg (a.ea s) [rt, rt2] with
    | .error k => .fault k
    | .ok t => (a.wb s t).adv len
  | .strd rt rt2 a =>
    match s.storeWords cfg (a.ea s) [s.r rt, s.r rt2] with
    | .error k => .fault k
    | .ok t => (a.wb s t).adv len
  | .ldm rn wb db rs pc =>
    let size := BitVec.ofNat 32 (4 * (rs.length + pc.toNat))
    let a := if db then s.r rn - size else s.r rn
    match s.loadRegs cfg a rs with
    | .error k => .fault k
    | .ok t =>
      let u := if wb then t.setR rn (if db then a else a + size) else t
      if pc then
        match u.load cfg true .w (a + BitVec.ofNat 32 (4 * rs.length)) with
        | .error k => .fault k
        | .ok (v, u) => bxTo cfg v u
      else u.adv len
  | .stm rn wb db rs =>
    let size := BitVec.ofNat 32 (4 * rs.length)
    let a := if db then s.r rn - size else s.r rn
    match s.storeWords cfg a (rs.map s.r) with
    | .error k => .fault k
    | .ok t => State.adv (if wb then t.setR rn (if db then a else a + size) else t) len
  | .ldrex sz rt rn d =>
    let a := s.r rn + d
    match s.load cfg true sz a with
    | .error k => .fault k
    | .ok (v, t) => State.adv { t.setR rt v with excl := some (a, sz) } len
  | .strex sz rd rt rn d =>
    let a := s.r rn + d
    if a.toNat % sz.bytes ≠ 0 then .fault (.unaligned a) else
    match s.excl with
    | none => (s.setR rd 1).adv len
    | some e =>
      -- Whether the monitor compares addresses is IMPLEMENTATION DEFINED, so a mismatch is refused.
      if e ≠ (a, sz) then .fault .unpredictable else
      match s.store cfg true sz a (s.r rt) with
      | .error k => .fault k
      | .ok t => State.adv { t.setR rd 0 with excl := none } len
  | .clrex => State.adv { s with excl := none } len
  | .b c d => if c.holds s.f then .next { s with pc := s.pc + 4 + d } else s.adv len
  | .bl d => .next { s.setR 14 ((s.pc + 4) ||| 1) with pc := s.pc + 4 + d }
  | .bx rm => bxTo cfg (s.get rm) s
  | .blx rm =>
    if (s.r rm).getLsbD 0 then
      .next { s.setR 14 ((s.pc + 2) ||| 1) with pc := s.r rm &&& 0xFFFFFFFE#32 }
    else .fault .invalidState
  | .movPc rm => .next { s with pc := s.get rm &&& 0xFFFFFFFE#32 }
  | .addPc rn rm => .next { s with pc := (s.get rn + s.get rm) &&& 0xFFFFFFFE#32 }
  | .cbz nz rn d =>
    if (s.r rn == 0) != nz then .next { s with pc := s.pc + 4 + d } else s.adv len
  | .tb half rn rm =>
    match s.load cfg cfg.strict (if half then .h else .b)
        (s.get rn + (if half then s.r rm <<< 1 else s.r rm)) with
    | .error k => .fault k
    | .ok (v, t) => .next { t with pc := s.pc + 4 + (v <<< 1) }
  | .it st => State.adv { s with it := st } len
  | .svc n => .host (.svc n) { s with pc := s.pc + len }
  | .bkpt n => .host (.bkpt n) { s with pc := s.pc + len }
  | .udf n => .fault (.undefined n)
  | .cps d i f => (cpsExec cfg s d i f).adv len
  | .mrs rd k => (s.setR rd (mrsVal s k)).adv len
  | .msr rn k => (msrExec cfg s k (s.r rn)).adv len

/-! ### IT blocks -/

/-- 16-bit data processing does not set flags inside an IT block. -/
def Instr.noFlags : Instr → Instr
  | .alu op _ rd rn o => .alu op false rd rn o
  | .mov _ rd o => .mov false rd o
  | .mvn _ rd o => .mvn false rd o
  | .shift t _ rd rn rm => .shift t false rd rn rm
  | .mul _ rd rn rm => .mul false rd rn rm
  | i => i

/-- Whether an instruction may stand in an IT block. Branches only as the `last` one.
`narrow`: 16-bit encoding (MOVS Rd, Rm has no form there). -/
def Instr.itOk (narrow last : Bool) : Instr → Bool
  | .it _ | .cbz .. | .cps .. => false
  | .mov true _ (.r _) => !narrow
  | .b c _ => last && c == .al
  | .bl _ | .bx _ | .blx _ | .movPc _ | .addPc .. | .tb .. => last
  | .ldr _ _ rt _ => last || rt != 15
  | .ldm _ _ _ _ pc => last || !pc
  | _ => true

def Instr.isBkpt : Instr → Bool
  | .bkpt _ => true
  | _ => false

def itAdvance (it : BitVec 8) : BitVec 8 :=
  if it &&& 7 = 0 then 0 else (it &&& 0xE0#8) ||| ((it <<< 1) &&& 0x1F#8)

/-- An instruction in an IT block: `s.it` is not 0. BKPT ignores the condition. -/
def execIt (cfg : Config) (i : Instr) (len : Word) (s : State) : Result :=
  let narrow := len == 2
  if i.itOk narrow (s.it &&& 15 == 8) = false then .fault .unpredictable
  else
    let t := { s with it := itAdvance s.it }
    if (condOf (s.it >>> 4).toNat).holds s.f = true ∨ i.isBkpt = true then
      exec cfg (if narrow then i.noFlags else i) len t
    else t.adv len

/-- Execute a decoded instruction at `s.pc`. -/
def issue (cfg : Config) (i : Instr) (len : Word) (s : State) : Result :=
  if s.it = 0 then exec cfg i len s else execIt cfg i len s

/-- Fetch, decode, execute one instruction. -/
def step (cfg : Config) (s : State) : Result :=
  if s.pc.getLsbD 0 then .fault (.fetch s.pc) else
  match fetch cfg s.mem s.pc with
  | none => .fault (.fetch s.pc)
  | some w1 =>
    if isWide w1 then
      match fetch cfg s.mem (s.pc + 2) with
      | none => .fault (.fetch (s.pc + 2))
      | some w2 =>
        match decode cfg.profile w1 w2 with
        | none => .unsupported w1 w2
        | some i => issue cfg i 4 s
    else
      match decode cfg.profile w1 0 with
      | none => .unsupported w1 0
      | some i => issue cfg i 2 s

/-! ### Runs -/

inductive Outcome where
  /-- PC reached the stop address. -/
  | done (s : State)
  /-- A step from `s` did not lead to a next state. -/
  | halted (r : Result) (s : State)
  | timeout (s : State)

/-- Run until PC is `stop`, at most `fuel` instructions. -/
def run (cfg : Config) (stop : Word) : Nat → State → Outcome
  | 0, s => if s.pc = stop then .done s else .timeout s
  | n + 1, s =>
    if s.pc = stop then .done s else
    match step cfg s with
    | .next t => run cfg stop n t
    | r => .halted r s

end CortexM.Machine
