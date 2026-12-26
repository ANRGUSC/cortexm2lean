import CortexM.CC2Lean
import CortexM.Machine.Image
import CortexM.Machine.Exec
/-!
What it means that a compiled function meets its contract when it is called by the rules of the
Arm procedure call standard (AAPCS32, base standard, no floating point registers).

Every claim about compiled code in this project is a `MeetsContract`. It reads: take any intended
input, put it at any addresses that `Fits` allows, start in any state that `Entry` allows. Then the
machine runs without a fault to the return address in a finite number of steps, and `Exit` holds.

The machine has only the memory that belongs to the call: the image, the stack and the regions of
the contract. Any other access is a fault, so a proof also shows that there is none.
-/
namespace CortexM.Machine
open CC2Lean

/-! ### Interface of a function -/

/-- A parameter, in the order of the C declaration. -/
inductive Param where
  /-- Integer of 1, 2, 4 or 8 bytes. -/
  | int (bytes : Nat) (signed : Bool)
  /-- Pointer to a byte region. A region that is not `writable` must be left as it was. -/
  | region (writable : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- Everything about the function that is not its code or its contract. -/
structure Signature where
  params : List Param
  /-- Size and signedness of the result, `none` for `void`. -/
  result : Option (Nat × Bool)
  /-- Bytes below the entry SP that the function may use, its callees included. -/
  stack : Nat
  deriving Repr, DecidableEq, Inhabited

/-- An integer as a register holds it: types below 4 bytes are zero- or sign-extended. -/
def extend (bytes : Nat) (signed : Bool) (v : BitVec 64) : Word :=
  match bytes, signed with
  | 1, false => (v.setWidth 8).setWidth 32
  | 1, true => (v.setWidth 8).signExtend 32
  | 2, false => (v.setWidth 16).setWidth 32
  | 2, true => (v.setWidth 16).signExtend 32
  | _, _ => v.setWidth 32

/-- Where the arguments go. Slots 0 to 3 are r0 to r3, slot `4 + j` is the stack word at `sp + 4 * j`.
Each argument takes the next free slot, an 8-byte integer the next free pair with an even first
slot (low word first). A pair that would start at slot 3 thus goes to the stack, and nothing after
it goes back to a register. `k` is the next free slot. Integers come from the scalars of the
contract input, pointers from the addresses of the regions. -/
def place : List Param → List (BitVec 64) → List Word → Nat → List (Nat × Word)
  | .int 8 _ :: ps, v :: vs, as, k =>
    (k + k % 2, v.setWidth 32) :: (k + k % 2 + 1, (v >>> 32).setWidth 32) :: place ps vs as (k + k % 2 + 2)
  | .int n sg :: ps, v :: vs, as, k => (k, extend n sg v) :: place ps vs as (k + 1)
  | .region _ :: ps, vs, a :: as, k => (k, a) :: place ps vs as (k + 1)
  | _, _, _, _ => []

/-- First free slot after all parameters. -/
def slots : List Param → Nat → Nat
  | [], k => k
  | .int 8 _ :: ps, k => slots ps (k + k % 2 + 2)
  | _ :: ps, k => slots ps (k + 1)

/-- Bytes of arguments on the stack. -/
def Signature.argBytes (g : Signature) : Nat := 4 * (slots g.params 0 - 4)

/-- `f(u32, u64, u8, region)`: the pair skips r1, the byte goes to the stack, and so does the rest. -/
example : place [.int 4 false, .int 8 false, .int 1 false, .region true] [1, 0x300000002, 4] [5] 0 =
    [(0, 1), (2, 2), (3, 3), (4, 4), (5, 5)] := by decide
/-- `f(u32, u32, u32, i64, u32, i8)`: the pair does not fit in r3 and nothing goes back there. -/
example : place [.int 4 false, .int 4 false, .int 4 false, .int 8 true, .int 4 false, .int 1 true] [1, 2, 3, 4, 5, 0xff] [] 0 =
    [(0, 1), (1, 2), (2, 3), (4, 4), (5, 0), (6, 5), (7, 0xffffffff)] := by decide

/-! ### Addresses chosen by the caller -/

structure Layout where
  /-- Address of each region, in the order of the parameters. -/
  addrs : List Word
  /-- SP at entry. -/
  sp : Word
  /-- Return address without the Thumb bit. -/
  ret : Word
  deriving Repr, DecidableEq, Inhabited

/-- First address and size. -/
abbrev Range := Nat × Nat

def Range.has (g : Range) (a : Nat) : Prop := g.1 ≤ a ∧ a < g.1 + g.2
instance (g : Range) (a : Nat) : Decidable (g.has a) := inferInstanceAs (Decidable (_ ∧ _))

/-- No common address. An empty range has none. -/
def Range.apart (g h : Range) : Prop := g.1 + g.2 ≤ h.1 ∨ h.1 + h.2 ≤ g.1 ∨ g.2 = 0 ∨ h.2 = 0
instance (g h : Range) : Decidable (g.apart h) := inferInstanceAs (Decidable (_ ∨ _))

def Chunk.range (c : Chunk) : Range := (c.base.toNat, c.size)

/-- The regions of the contract. -/
def Layout.regions (l : Layout) (i : In) : List Range :=
  List.zipWith (fun a bs => (a.toNat, bs.length)) l.addrs i.regions

/-- The stack of the call: `g.stack` bytes below SP and the arguments from SP on. -/
def Layout.stack (l : Layout) (g : Signature) : Range := (l.sp.toNat - g.stack, g.stack + g.argBytes)

/-- All memory of the call. -/
def ranges (img : Image) (g : Signature) (i : In) (l : Layout) : List Range :=
  img.code.map Chunk.range ++ img.data.map Chunk.range ++ l.stack g :: l.regions i

/-- One scalar per integer parameter, zero-extended from its declared width as `CC2Lean.In` says,
and one region per pointer. -/
def typed : List Param → List (BitVec 64) → List (List Byte) → Bool
  | [], [], [] => true
  | .int n _ :: ps, v :: vs, rs => decide (v.toNat < 2 ^ (8 * n)) && typed ps vs rs
  | .region _ :: ps, vs, _ :: rs => typed ps vs rs
  | _, _, _ => false

/-- The conditions on input and addresses. All are standard duties of a caller. -/
structure Fits (img : Image) (g : Signature) (i : In) (l : Layout) : Prop where
  /-- The input has the types of the parameters. -/
  typed : typed g.params i.scalars i.regions = true
  /-- Every region has an address. -/
  addrs : l.addrs.length = i.regions.length
  /-- No pointer is null, that of an empty region included. Any alignment is allowed. -/
  nonnull : 0 ∉ l.addrs
  /-- SP is a multiple of 8, as the AAPCS asks at a call. -/
  aligned : l.sp.toNat % 8 = 0
  /-- There is room for the stack that the function needs. -/
  room : g.stack ≤ l.sp.toNat
  /-- No range reaches the end of the address space, so none wraps. -/
  bounded : ∀ r ∈ ranges img g i l, r.1 + r.2 < 2 ^ 32
  /-- Image, stack and regions have no address in common, and neither have two regions. -/
  apart : (ranges img g i l).Pairwise Range.apart
  /-- The return address is an even address where code can be, outside all of these. -/
  ret : l.ret.toNat % 2 = 0 ∧ l.ret.toNat < 0xE0000000 ∧ ∀ r ∈ ranges img g i l, ¬ r.has l.ret.toNat

instance (img g i l) : Decidable (Fits img g i l) :=
  decidable_of_iff
    (typed g.params i.scalars i.regions = true ∧ l.addrs.length = i.regions.length ∧
      0 ∉ l.addrs ∧ l.sp.toNat % 8 = 0 ∧ g.stack ≤ l.sp.toNat ∧
      (∀ r ∈ ranges img g i l, r.1 + r.2 < 2 ^ 32) ∧ (ranges img g i l).Pairwise Range.apart ∧
      l.ret.toNat % 2 = 0 ∧ l.ret.toNat < 0xE0000000 ∧ ∀ r ∈ ranges img g i l, ¬ r.has l.ret.toNat)
    ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩,
     fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

/-- The machine during the call. Code and constants of the image can be read and executed, all
other memory of the call can be read and written, and nothing else is there. The rest is as after
reset: unaligned word access allowed on ARMv7-M, division by zero gives 0. -/
def callConfig (img : Image) (g : Signature) (i : In) (l : Layout) : Config where
  profile := img.profile
  regions :=
    img.code.map (fun c => ⟨c.base, c.size, .rom⟩) ++ img.data.map (fun c => ⟨c.base, c.size, .ram false⟩) ++
    ⟨BitVec.ofNat 32 (l.stack g).1, (l.stack g).2, .ram false⟩ ::
    List.zipWith (fun a bs => ⟨a, bs.length, .ram false⟩) l.addrs i.regions
  rom := img.rom

/-! ### Entry -/

/-- A slot of `place` holds this value. -/
def holds (s : State) (sp : Word) (w : Nat × Word) : Prop :=
  if h : w.1 < 4 then s.r ⟨w.1, by omega⟩ = w.2
  else s.mem.read .w (sp + BitVec.ofNat 32 (4 * (w.1 - 4))) = w.2

/-- `bs` is in memory from `a` on. -/
def bytesAt (m : Mem) (a : Word) (bs : List Byte) : Prop :=
  ∀ j (h : j < bs.length), m (a + BitVec.ofNat 32 j) = bs[j]

/-- The state in which the function starts. Whatever is not named here can be anything: the other
registers, the flags, the stack below SP, interrupt masks and privilege. -/
structure Entry (img : Image) (g : Signature) (i : In) (l : Layout) (s : State) : Prop where
  /-- At the first instruction of the function. -/
  pc : s.pc = img.entry
  /-- Not inside an IT block. -/
  it : s.it = 0
  /-- Thread mode. -/
  thread : s.sys.ipsr = 0
  sp : s.r 13 = l.sp
  /-- LR is the return address with the Thumb bit. -/
  lr : s.r 14 = l.ret + 1
  /-- The arguments are in r0 to r3 and on the stack. -/
  args : ∀ w ∈ place g.params i.scalars l.addrs 0, holds s l.sp w
  /-- The regions hold the bytes of the input. -/
  regions : ∀ x ∈ l.addrs.zip i.regions, bytesAt s.mem x.1 x.2
  /-- Writable data of the image has the initial values of the ELF. -/
  data : ∀ c ∈ img.data, ∀ j < c.size, s.mem (c.base + BitVec.ofNat 32 j) = c.byte j

/-! ### Exit -/

/-- The result as the contract sees it: zero-extended from its width, 0 for `void`. -/
def resultOf (res : Option (Nat × Bool)) (s : State) : BitVec 64 :=
  match res with
  | none => 0
  | some (8, _) => s.r 1 ++ s.r 0
  | some (n, _) => ((s.r 0).setWidth (8 * n)).setWidth 64

/-- The outcome as the contract sees it. -/
def outcome (g : Signature) (i : In) (l : Layout) (s : State) : Out where
  ret := resultOf g.result s
  regions := List.zipWith (fun a bs => (List.range bs.length).map fun j => s.mem (a + BitVec.ofNat 32 j))
    l.addrs i.regions

/-- Regions behind the pointers that are declared writable. -/
def writable : List Param → List Range → List Range
  | .region w :: ps, r :: rs => if w then r :: writable ps rs else writable ps rs
  | .int _ _ :: ps, rs => writable ps rs
  | _, _ => []

/-- The memory that a call may change: the writable regions, its stack with the argument words
(the AAPCS gives them to the callee) and the writable data of the image. -/
def mayChange (img : Image) (g : Signature) (i : In) (l : Layout) : List Range :=
  img.data.map Chunk.range ++ l.stack g :: writable g.params (l.regions i)

/-- What holds when the function has returned. `s` is the entry state, `s'` the final one. -/
structure Exit (img : Image) (g : Signature) (c : Contract) (i : In) (l : Layout) (s s' : State) : Prop where
  /-- At the return address. -/
  pc : s'.pc = l.ret
  it : s'.it = 0
  /-- SP and r4 to r11 are as at entry. -/
  saved : ∀ k : Reg, 4 ≤ k.val ∧ k.val ≤ 11 ∨ k.val = 13 → s'.r k = s.r k
  /-- Mode, masks and stack selection are as at entry, and no device was read or written. -/
  sys : s'.sys = s.sys ∧ s'.trace = s.trace ∧ s'.reads = s.reads
  /-- A result below 4 bytes is extended to the whole of r0. -/
  extended : ∀ r ∈ g.result, r.1 < 4 → s'.r 0 = extend r.1 r.2 (resultOf g.result s')
  /-- The contract holds between the input and the outcome. -/
  post : c.post i (outcome g i l s') = true
  /-- All memory that the call may not change is as at entry. -/
  frame : ∀ a : Word, (∀ r ∈ mayChange img g i l, ¬ r.has a.toNat) → s'.mem a = s.mem a

/-! ### The claim -/

/-- The code of `img` meets contract `c` as a function with interface `g`: for every intended input,
all addresses and every entry state it returns after finitely many steps, without a fault, an
unsupported instruction or a host call on the way (`run` gives `done` in no other case). -/
def MeetsContract (img : Image) (g : Signature) (c : Contract) : Prop :=
  ∀ (i : In) (l : Layout) (s : State), c.pre i = true → Fits img g i l → Entry img g i l s →
    ∃ n s', run (callConfig img g i l) l.ret n s = .done s' ∧ Exit img g c i l s s'

/-! ### The entry conditions can be met

A `MeetsContract` says nothing about inputs for which `Fits` and `Entry` fail. `entryState` is a
state that meets `Entry` whenever `Fits` holds, and `Fits` is decidable, so one evaluation per
function shows that its theorem is not empty (`Callable`). The replay starts from the same state. -/

/-- `bs` at `a`, the rest as in `m`. -/
def putBytes (a : Word) (bs : List Byte) (m : Mem) : Mem := fun x =>
  if h : (x - a).toNat < bs.length then bs[(x - a).toNat] else m x

/-- Slots in registers. -/
def putRegs (ws : List (Nat × Word)) (r : Reg → Word) : Reg → Word :=
  ws.foldr (fun w r => if h : w.1 < 4 then upd r ⟨w.1, by omega⟩ w.2 else r) r

/-- Slots on the stack. -/
def putStack (sp : Word) (ws : List (Nat × Word)) (m : Mem) : Mem :=
  ws.foldr (fun w m => if w.1 < 4 then m else Mem.write m .w (sp + BitVec.ofNat 32 (4 * (w.1 - 4))) w.2) m

/-- The entry state with `r` and `m` where the convention says nothing. -/
def entryState (img : Image) (g : Signature) (i : In) (l : Layout) (r : Reg → Word) (f : Flags) (m : Mem) : State where
  r := putRegs (place g.params i.scalars l.addrs 0) (upd (upd r 13 l.sp) 14 (l.ret + 1))
  pc := img.entry
  f := f
  mem := (l.addrs.zip i.regions).foldr (fun x m => putBytes x.1 x.2 m)
    (putStack l.sp (place g.params i.scalars l.addrs 0) (chunkMem img.data m))

/-- Some intended input can be put into memory together with the image and the stack. -/
def Callable (img : Image) (g : Signature) (c : Contract) : Prop :=
  ∃ i l, c.pre i = true ∧ Fits img g i l

end CortexM.Machine
