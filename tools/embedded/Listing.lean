import CortexM.Embedded.Host
import blinky.Image
import systick.Image
import echo.ImageV6m
import echo.ImageV7m
/-!
Prints the theorems of a `Code.lean`, one per instruction from address LO up to HI (hexadecimal):
`lake env lean --run tools/embedded/Listing.lean blinky 80001bc 8000208`, or `echo.v7m 40 ca`
The kernel checks every line of the output in `Code.lean`, so nothing here has to be trusted.
-/
open CortexM.Machine

/-- The instruction as a term without the `CortexM.Machine.` prefixes. -/
def showInstr (i : Instr) : String :=
  let s := (Std.Format.pretty (repr i) 100000)
  (s.replace "CortexM.Machine." "").replace "\n" " "

partial def listing (plain : Bool) (img : Image) (a stop : Nat) : List String :=
  if stop ≤ a then [] else
  match instrAt (if plain then plainBoard img.profile img.rom else stm32f4 img.profile img.rom) (.ofNat 32 a) with
  | none => listing plain img (a + 2) stop
  | some (i, len) =>
    let h := (BitVec.ofNat 32 a).toHex
    let name := "i" ++ String.ofList (h.toList.drop 5)
    let board := if plain then "plainBoard ." ++ (if img.profile = .v6m then "v6m" else "v7m") else "stm32f4 p"
    s!"theorem {name} : instrAt ({board} flash) 0x{h}#32 =\n    some ({showInstr i}, {len.toNat}#32) := by {if plain then "pcode" else "code"} h" ::
      listing plain img (a + len.toNat) stop

def hex (s : String) : Nat := s.foldl (init := 0) fun n c =>
  16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)

def main : List String → IO Unit
  | [name, lo, hi] => do
    let img ← match name with
      | "blinky" => pure (false, Blinky.image)
      | "systick" => pure (false, Systick.image)
      | "echo.v6m" => pure (true, EchoV6m.image)
      | "echo.v7m" => pure (true, EchoV7m.image)
      | _ => throw (.userError "add the image to this file first")
    (listing img.1 img.2 (hex lo) (hex hi)).forM IO.println
  | _ => throw (.userError "usage: Listing.lean NAME LO HI")
