import CortexM.Embedded.Stm32
/-!
Prints one theorem per instruction of an image: `lake env lean --run`-style script, used once per
example by `tools/embedded/listing.sh`. The kernel checks every line of its output, so nothing here
has to be trusted.
-/
open CortexM.Machine

/-- The instruction as a term without the `CortexM.Machine.` prefixes. -/
def showInstr (i : Instr) : String :=
  let s := (Std.Format.pretty (repr i) 100000)
  (s.replace "CortexM.Machine." "").replace "\n" " "

partial def listing (img : Image) (a stop : Nat) : List String :=
  if stop ≤ a then [] else
  match instrAt (stm32f4 img.profile img.rom) (.ofNat 32 a) with
  | none => listing img (a + 2) stop
  | some (i, len) =>
    let h := (BitVec.ofNat 32 a).toHex
    let name := "i" ++ String.ofList (h.toList.drop 5)
    s!"theorem {name} : instrAt (stm32f4 p flash) 0x{h}#32 =\n    some ({showInstr i}, {len.toNat}#32) := by code h" ::
      listing img (a + len.toNat) stop
