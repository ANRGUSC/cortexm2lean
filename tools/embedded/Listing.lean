import CortexM.Embedded.Stm32
import blinky.Image
import systick.Image
/-!
Prints the theorems of a `Code.lean`, one per instruction from address LO up to HI (hexadecimal):
`lake env lean --run tools/embedded/Listing.lean blinky 80001bc 8000208`
The kernel checks every line of the output in `Code.lean`, so nothing here has to be trusted.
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

def hex (s : String) : Nat := s.foldl (init := 0) fun n c =>
  16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)

def main : List String → IO Unit
  | [name, lo, hi] => do
    let img ← match name with
      | "blinky" => pure Blinky.image
      | "systick" => pure Systick.image
      | _ => throw (.userError "add the image to this file first")
    (listing img (hex lo) (hex hi)).forM IO.println
  | _ => throw (.userError "usage: Listing.lean NAME LO HI")
