/-!
State and memory of the Thumb machine model (ARMv6-M and ARMv7-M, no DSP, no FP).

* Flash contents live in the configuration (`Config.rom`), not in the state. No store can change
  them, so instruction fetch from flash never depends on the state.
* RAM contents live in `State.mem`. Every access goes through the region map. An access that no
  region covers, or that a region does not permit, is a `Fault`, never a default value.
* A read of a device region takes its value from the oracle `State.dev`, a write appends to
  `State.trace`.

Usual normal form in proofs: a flat `State` structure whose `r` is a chain of `upd`.
-/
namespace CortexM.Machine

abbrev Word := BitVec 32
abbrev Byte := BitVec 8
/-- 0-12, 13 = active stack pointer, 14 = LR, 15 = PC as an operand. -/
abbrev Reg := Fin 16
abbrev Mem := Word → Byte

inductive Profile | v6m | v7m
  deriving Repr, DecidableEq, Inhabited

/-! ### Accesses and regions -/

inductive Size | b | h | w
  deriving Repr, DecidableEq, Inhabited

@[simp] def Size.bytes : Size → Nat
  | .b => 1 | .h => 2 | .w => 4

inductive Kind
  /-- Read and execute, contents in `Config.rom`. -/
  | rom
  /-- Read and write, contents in `State.mem`; `exec` also permits instruction fetch. -/
  | ram (exec : Bool)
  /-- Peripheral: reads from the oracle, writes to the trace. -/
  | dev
  deriving Repr, DecidableEq, Inhabited

structure Region where
  base : Word
  size : Nat
  kind : Kind
  deriving Repr, DecidableEq, Inhabited

/-- All of `[a, a+n)` lies in the region. In `Nat`, so nothing wraps. -/
def Region.covers (g : Region) (a : Word) (n : Nat) : Bool :=
  decide (g.base.toNat ≤ a.toNat ∧ a.toNat + n ≤ g.base.toNat + g.size)

structure Config where
  profile : Profile := .v7m
  regions : List Region
  /-- Contents of all `rom` regions. -/
  rom : Mem
  /-- CCR.UNALIGN_TRP (ARMv6-M always traps). -/
  unalignTrap : Bool := false
  /-- CCR.DIV_0_TRP. When false a division by zero gives 0. -/
  divTrap : Bool := false
  /-- CCR.STKALIGN: exception frames are 8-byte aligned (always so on ARMv6-M). -/
  stkAlign : Bool := true
  /-- Group priority of each exception number, fixed during a run. Lower is more urgent. -/
  prio : Nat → Int := fun n => if n = 1 then -3 else if n = 2 then -2 else if n = 3 then -1 else 0
  /-- Implemented bits of BASEPRI. -/
  prioMask : Byte := 0xff#8

/-- The kind of the first region that covers `[a, a+n)`. -/
def kindIn : List Region → Word → Nat → Option Kind
  | [], _, _ => none
  | g :: gs, a, n => if g.covers a n then some g.kind else kindIn gs a n

def Config.kindAt (cfg : Config) (a : Word) (n : Nat) : Option Kind := kindIn cfg.regions a n

/-- Unaligned word and halfword accesses fault. -/
def Config.strict (cfg : Config) : Bool := cfg.profile == .v6m || cfg.unalignTrap

/-- Flash image packed in one number, byte `i` at bits `8i`. One shift per lookup in the kernel. -/
def romOfNat (base : Word) (img : Nat) : Mem :=
  fun a => BitVec.ofNat 8 (img >>> (8 * (a.toNat - base.toNat)))

/-! ### Memory as a function -/

/-- Little-endian read, zero-extended. -/
def Mem.read (m : Mem) (sz : Size) (a : Word) : Word :=
  match sz with
  | .b => (m a).setWidth 32
  | .h => (m (a + 1) ++ m a).setWidth 32
  | .w => m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

/-- Little-endian write of the low `sz.bytes` bytes of `v`. -/
def Mem.write (m : Mem) (sz : Size) (a v : Word) : Mem :=
  fun x => let d := (x - a).toNat
    if d < sz.bytes then v.extractLsb' (8 * d) 8 else m x

/-- The low `sz.bytes` bytes, zero-extended. -/
def Size.trunc (sz : Size) (v : Word) : Word :=
  match sz with
  | .b => (v.setWidth 8).setWidth 32
  | .h => (v.setWidth 16).setWidth 32
  | .w => v

/-! ### State -/

structure Flags where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false
  deriving Repr, DecidableEq, Inhabited

inductive Ev where
  /-- Store of `size` bytes to a device address, value zero-extended. -/
  | write (size : Nat) (addr val : Word)
  /-- Entry of the exception with this number. -/
  | exc (num : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- System registers other than the active stack pointer. -/
structure Sys where
  /-- Exception number, 0 in Thread mode. -/
  ipsr : Nat := 0
  /-- The stack pointer that is not active: PSP while MSP is in `r 13` and the other way round. -/
  spOther : Word := 0
  /-- CONTROL.SPSEL: Thread mode uses PSP. Always false in Handler mode. -/
  spsel : Bool := false
  /-- CONTROL.nPRIV. -/
  npriv : Bool := false
  primask : Bool := false
  faultmask : Bool := false
  basepri : Byte := 0
  /-- Active exceptions, innermost first. -/
  active : List Nat := []
  /-- Vector table address. A word store to 0xE000ED08 changes it. -/
  vtor : Word := 0
  deriving Repr, DecidableEq, Inhabited

structure State where
  r : Reg → Word
  /-- Address of the next instruction. Index 15 of `r` is not used. -/
  pc : Word
  f : Flags := {}
  /-- Sticky saturation flag. -/
  q : Bool := false
  /-- ITSTATE, 0 outside an IT block. -/
  it : BitVec 8 := 0
  mem : Mem
  sys : Sys := {}
  /-- Local exclusive monitor: address and size of the open LDREX. -/
  excl : Option (Word × Size) := none
  /-- Value of the `n`-th device read (from 0) at this address. Low bytes are used. -/
  dev : Nat → Word → Word := fun _ _ => 0
  /-- Number of device reads so far. -/
  reads : Nat := 0
  /-- Device writes and exception entries, oldest first. -/
  trace : List Ev := []

/-- Register file update. -/
def upd (f : Reg → Word) (i : Reg) (v : Word) : Reg → Word := fun j => if j = i then v else f j

/-- Write R0-R12, SP or LR as given. See `State.setSp` for the forms that clear SP bits 1:0. -/
@[simp] def State.setR (s : State) (i : Reg) (v : Word) : State := { s with r := upd s.r i v }

/-- Register as an operand: index 15 is the instruction address plus 4. -/
def State.get (s : State) (i : Reg) : Word := if i = 15 then s.pc + 4 else s.r i

/-! ### Outcomes -/

inductive Fault where
  /-- No region covers the access or the region does not permit it. -/
  | access (addr : Word) (size : Nat) (write : Bool)
  | fetch (addr : Word)
  | unaligned (addr : Word)
  | divByZero
  /-- Branch to an address with bit 0 clear, or a return to a state with the T bit clear. -/
  | invalidState
  /-- Bad EXC_RETURN or bad exception frame. -/
  | invalidPc
  /-- UDF. -/
  | undefined (imm : Nat)
  /-- UNPREDICTABLE because of the state, for example a branch in the middle of an IT block. -/
  | unpredictable
  deriving Repr, DecidableEq, Inhabited

inductive HostCall where
  | svc (imm : Nat)
  | bkpt (imm : Nat)
  deriving Repr, DecidableEq, Inhabited

inductive Result where
  | next (s : State)
  | fault (k : Fault)
  /-- The model has no meaning for this encoding (second halfword 0 if 16-bit). -/
  | unsupported (w1 w2 : BitVec 16)
  /-- SVC or BKPT. `s` is the state after it, with PC at the following instruction. The caller
  serves the call, or applies `enterException cfg 11 s` for the architectural SVC. -/
  | host (h : HostCall) (s : State)
  deriving Inhabited

/-! ### Checked accesses -/

/-- `strict` requires natural alignment. A device access always needs it. -/
def State.load (cfg : Config) (s : State) (strict : Bool) (sz : Size) (a : Word) :
    Except Fault (Word × State) :=
  if strict = true ∧ a.toNat % sz.bytes ≠ 0 then .error (.unaligned a) else
  match cfg.kindAt a sz.bytes with
  | some .rom => .ok (cfg.rom.read sz a, s)
  | some (.ram _) => .ok (Mem.read s.mem sz a, s)
  | some .dev =>
    if a.toNat % sz.bytes ≠ 0 then .error (.unaligned a)
    else .ok (sz.trunc (s.dev s.reads a), { s with reads := s.reads + 1 })
  | none => .error (.access a sz.bytes false)

/-- Effect of a device write: the event, and VTOR if that is what it writes. -/
def State.devWrite (s : State) (sz : Size) (a v : Word) : State :=
  { s with
    trace := s.trace ++ [.write sz.bytes a (sz.trunc v)]
    sys := if a = 0xE000ED08#32 ∧ sz = .w then { s.sys with vtor := v &&& 0xFFFFFF80#32 } else s.sys }

def State.store (cfg : Config) (s : State) (strict : Bool) (sz : Size) (a v : Word) :
    Except Fault State :=
  if strict = true ∧ a.toNat % sz.bytes ≠ 0 then .error (.unaligned a) else
  match cfg.kindAt a sz.bytes with
  | some (.ram _) => .ok { s with mem := Mem.write s.mem sz a v }
  | some .dev =>
    if a.toNat % sz.bytes ≠ 0 then .error (.unaligned a) else .ok (s.devWrite sz a v)
  | _ => .error (.access a sz.bytes true)

/-- Halfword fetch through the region map. -/
def fetch (cfg : Config) (m : Mem) (a : Word) : Option (BitVec 16) :=
  match cfg.kindAt a 2 with
  | some .rom => some (cfg.rom (a + 1) ++ cfg.rom a)
  | some (.ram true) => some (m (a + 1) ++ m a)
  | _ => none

/-! ### Read-over-write lemmas -/

@[simp] theorem upd_apply (f : Reg → Word) (i j : Reg) (v : Word) :
    upd f i v j = if j = i then v else f j := rfl

theorem upd_same (f : Reg → Word) (i : Reg) (v : Word) : upd f i v i = v := by simp

theorem upd_ne (f : Reg → Word) {i j : Reg} (v : Word) (h : j ≠ i) : upd f i v j = f j := by simp [h]

theorem upd_upd (f : Reg → Word) (i : Reg) (v w : Word) : upd (upd f i v) i w = upd f i w := by
  funext j; simp only [upd]; split <;> rfl

theorem upd_comm (f : Reg → Word) {i j : Reg} (h : i ≠ j) (v w : Word) :
    upd (upd f i v) j w = upd (upd f j w) i v := by
  funext k; simp only [upd]
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all

theorem get_of_ne (s : State) {i : Reg} (h : i ≠ 15) : s.get i = s.r i := by simp [State.get, h]

/-- `[a, a+n)` and `[b, b+k)` share no address, wrap-around included. -/
def Disj (a : Word) (n : Nat) (b : Word) (k : Nat) : Prop :=
  n ≤ (b - a).toNat ∧ k ≤ (a - b).toNat

instance (a n b k) : Decidable (Disj a n b k) := inferInstanceAs (Decidable (_ ∧ _))

theorem Disj.symm {a n b k} (h : Disj a n b k) : Disj b k a n := ⟨h.2, h.1⟩

/-- Disjointness for ranges that do not wrap, as linear arithmetic. -/
theorem Disj.of_nat {a b : Word} {n k : Nat} (ha : a.toNat + n ≤ 2 ^ 32) (hb : b.toNat + k ≤ 2 ^ 32)
    (hn : 0 < n) (hk : 0 < k) (h : a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat) :
    Disj a n b k := by
  unfold Disj; rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt; omega

/-- Frame: a byte outside the stored range is unchanged. -/
theorem write_frame (m : Mem) (sz : Size) (a v x : Word) (h : sz.bytes ≤ (x - a).toNat) :
    Mem.write m sz a v x = m x := by
  simp only [Mem.write]; rw [ite_eq_right (by omega)]

theorem write_byte (m : Mem) (sz : Size) (a v x : Word) (h : (x - a).toNat < sz.bytes) :
    Mem.write m sz a v x = v.extractLsb' (8 * (x - a).toNat) 8 := by
  simp only [Mem.write]; rw [ite_eq_left h]

private theorem off (a : Word) (i : Nat) (h : i < 4) : (a + BitVec.ofNat 32 i - a).toNat = i := by
  have : a + BitVec.ofNat 32 i - a = BitVec.ofNat 32 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [this, BitVec.toNat_ofNat]; omega

/-- A read sees only its own bytes. -/
theorem read_congr {m m' : Mem} {sz : Size} {a : Word}
    (h : ∀ i < sz.bytes, m (a + BitVec.ofNat 32 i) = m' (a + BitVec.ofNat 32 i)) :
    m.read sz a = m'.read sz a := by
  have h0 := h 0 (by cases sz <;> decide)
  simp only [BitVec.add_zero] at h0
  cases sz
  · simp only [Mem.read, h0]
  · have h1 := h 1 (by decide)
    simp only [Mem.read, h0]; exact congrArg (fun x : Byte => (x ++ m' a).setWidth 32) h1
  · have h1 : m (a + 1) = m' (a + 1) := h 1 (by decide)
    have h2 : m (a + 2) = m' (a + 2) := h 2 (by decide)
    have h3 : m (a + 3) = m' (a + 3) := h 3 (by decide)
    simp only [Mem.read, h0, h1, h2, h3]

/-- Read over a disjoint write, any sizes. -/
theorem read_write_disj (m : Mem) {sz sz' : Size} {a b : Word} (v : Word)
    (h : Disj a sz.bytes b sz'.bytes) : (Mem.write m sz a v).read sz' b = m.read sz' b := by
  apply read_congr
  intro i hi
  apply write_frame
  obtain ⟨h1, h2⟩ := h
  have e : (b + BitVec.ofNat 32 i - a) = (b - a) + BitVec.ofNat 32 i := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_comm (-a)]
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  have h4 : sz'.bytes ≤ 4 := by cases sz' <;> decide
  have h5 : sz.bytes ≤ 4 := by cases sz <;> decide
  rw [BitVec.toNat_sub] at h1 h2 ⊢
  have := a.isLt; have := b.isLt; omega

/-- Read back what was written. -/
@[simp] theorem read_write_same (m : Mem) (sz : Size) (a v : Word) :
    (Mem.write m sz a v).read sz a = sz.trunc v := by
  have e0 : (a - a).toNat = 0 := by simp
  have e1 : (a + 1 - a).toNat = 1 := off a 1 (by decide)
  have e2 : (a + 2 - a).toNat = 2 := off a 2 (by decide)
  have e3 : (a + 3 - a).toNat = 3 := off a 3 (by decide)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases sz <;> simp only [Mem.read, Mem.write, Size.trunc, Size.bytes, e0, e1, e2, e3,
    Nat.lt_add_one, Nat.reduceLT, ite_true, Nat.reduceMul, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  · by_cases h : i < 8 <;> simp [h]
  · by_cases h : i < 8
    · simp [h, show i < 16 by omega]
    · by_cases h' : i < 16
      · simp [h, h', show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
      · simp [h, h', show ¬ i - 8 < 8 by omega]
  · by_cases h : i < 8
    · simp [h]
    · by_cases h' : i < 16
      · simp [h, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
      · by_cases h'' : i < 24
        · simp [h, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
            show 16 + (i - 8 - 8) = i by omega]
        · simp [h, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
            show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

/-- Same base, two constant offsets. `simp` decides the side condition on literals. -/
theorem read_write_off (m : Mem) {sz sz' : Size} (p i j v : Word)
    (h : Disj i sz.bytes j sz'.bytes) :
    (Mem.write m sz (p + i) v).read sz' (p + j) = m.read sz' (p + j) := by
  apply read_write_disj
  have e : ∀ i j : Word, (p + j) - (p + i) = j - i := by
    intro i j; simp only [← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_add]
    have := p.isLt; have := i.isLt; have := j.isLt; omega
  unfold Disj; rw [e, e]; exact h

theorem read_write_off0 (m : Mem) {sz sz' : Size} (p j v : Word)
    (h : Disj 0 sz.bytes j sz'.bytes) :
    (Mem.write m sz p v).read sz' (p + j) = m.read sz' (p + j) := by
  have := read_write_off m p 0 j v h; simpa using this

theorem read_write_off0' (m : Mem) {sz sz' : Size} (p i v : Word)
    (h : Disj i sz.bytes 0 sz'.bytes) :
    (Mem.write m sz (p + i) v).read sz' p = m.read sz' p := by
  have := read_write_off m p i 0 v h; simpa using this

/-- Memory of a successful store. -/
theorem store_ram {cfg : Config} {s : State} {st : Bool} {sz : Size} {a v : Word} {x : Bool}
    (hk : cfg.kindAt a sz.bytes = some (.ram x)) (ha : st = true → a.toNat % sz.bytes = 0) :
    s.store cfg st sz a v = .ok { s with mem := Mem.write s.mem sz a v } := by
  have : ¬ (st = true ∧ a.toNat % sz.bytes ≠ 0) := fun h => h.2 (ha h.1)
  simp only [State.store, ite_eq_right this, hk]

theorem load_ram {cfg : Config} {s : State} {st : Bool} {sz : Size} {a : Word} {x : Bool}
    (hk : cfg.kindAt a sz.bytes = some (.ram x)) (ha : st = true → a.toNat % sz.bytes = 0) :
    s.load cfg st sz a = .ok (s.mem.read sz a, s) := by
  have : ¬ (st = true ∧ a.toNat % sz.bytes ≠ 0) := fun h => h.2 (ha h.1)
  simp only [State.load, ite_eq_right this, hk]

theorem load_rom {cfg : Config} {s : State} {st : Bool} {sz : Size} {a : Word}
    (hk : cfg.kindAt a sz.bytes = some .rom) (ha : st = true → a.toNat % sz.bytes = 0) :
    s.load cfg st sz a = .ok (cfg.rom.read sz a, s) := by
  have : ¬ (st = true ∧ a.toNat % sz.bytes ≠ 0) := fun h => h.2 (ha h.1)
  simp only [State.load, ite_eq_right this, hk]

/-- No successful store changes a byte outside its range. -/
theorem store_frame {cfg : Config} {s s' : State} {st : Bool} {sz : Size} {a v : Word}
    (h : s.store cfg st sz a v = .ok s') {x : Word} (hx : sz.bytes ≤ (x - a).toNat) :
    s'.mem x = s.mem x := by
  unfold State.store at h
  split at h
  · cases h
  · split at h
    · cases h; exact write_frame _ _ _ _ _ hx
    · split at h
      · cases h
      · cases h; rfl
    · cases h

end CortexM.Machine
