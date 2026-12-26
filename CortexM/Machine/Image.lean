import CortexM.Machine.State
/-!
A program image taken from a linked ELF: the bytes that a call can reach, at their addresses.
`tools/cohort/importer.py` writes values of this type, `tools/cohort/check_image.py` compares them
with the ELF again.
-/
namespace CortexM.Machine

/-- Bytes in one number of a `Block` list. -/
def blockBytes : Nat := 1024

/-- `size` bytes from `base`. Byte `i` is at bits `8 * (i % 1024)` of `blocks[i / 1024]`.
Blocks that are left out are zero, as in `.bss`. -/
structure Chunk where
  base : Word
  size : Nat
  blocks : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- Byte `i` of the chunk. -/
def Chunk.byte (c : Chunk) (i : Nat) : Byte :=
  BitVec.ofNat 8 (c.blocks.getD (i / blockBytes) 0 >>> (8 * (i % blockBytes)))

structure Image where
  profile : Profile
  /-- SHA-256 of the ELF that the bytes come from. -/
  sha256 : String
  /-- Address of the first instruction (without the Thumb bit). -/
  entry : Word
  /-- Code and constants: read and execute. -/
  code : List Chunk
  /-- Writable data with its initial contents. -/
  data : List Chunk
  deriving Repr, DecidableEq, Inhabited

/-- Contents of the first chunk that holds `a`, `other a` elsewhere. -/
def chunkMem : List Chunk → Mem → Mem
  | [], other, a => other a
  | c :: cs, other, a =>
    let i := a.toNat - c.base.toNat
    if c.base.toNat ≤ a.toNat ∧ i < c.size then c.byte i else chunkMem cs other a

def Image.rom (img : Image) : Mem := chunkMem img.code fun _ => 0

end CortexM.Machine
