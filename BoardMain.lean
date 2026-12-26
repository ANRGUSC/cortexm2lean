import CortexM.Machine.Runner
import CortexM.Embedded.Stm32
import blinky.Image
import systick.Image
import echo.ImageV6m
import echo.ImageV7m
import CortexM.Embedded.Host
/-!
Runs the two board programs in the machine model, for the comparison with emulators in
`tests/embedded`: `board FILE`. Each line is one run, with decimal numbers:
* `blinky K DELAY r0 r1 r2`: up to `K` device writes. `DELAY` replaces the loop count 999999 in flash
  if it is not 0, because a full delay takes seven million instructions.
* `systick TAIL r0 r1 r2 r3 gap gap ...`: the schedule of `IRun`.
* `echo v6m|v7m WORD WORD ...`: the program with these strings in its mailbox, each a number of its
  bytes with a leading 1. The first one is the program's name. Prints exit status, output length, error length and output.
`r0 ...` are the values of the device reads in order. Prints the observed events as `size addr value`
triples (`0 15 0` is a SysTick entry), for systick the word at 0x20000004 and the number of
instructions at the end. Any fault ends the run with a message that starts with `stopped`.
It uses the same `reset`, `step` and `enterException` as the theorems, through `Fast`.
-/
open CortexM.Machine

def start (img : Image) (patch : Mem → Mem) (reads : List (Word × Word)) : Except String Fast :=
  let junk : Mem := fun a => .ofNat 8 (a.toNat * 73 + a.toNat / 256 * 151 + 41)
  let cfg := stm32f4 img.profile (patch fun a => if img.has a 1 then img.rom a else junk a)
  let dev : Nat → Word → Word := fun n a => match reads[n]? with
    | some (b, v) => if a = b then v else 0xBAD0BAD0#32
    | none => 0xBAD0BAD0#32
  let s : State := { r := fun i => .ofNat 32 (0x9E3779B9 * (i.val + 1)), pc := 0, mem := junk, dev }
  match reset cfg s with
  | .next s =>
    -- the table of decoded instructions covers the image, not all of flash
    let f := Fast.init { cfg with regions := ⟨0x08000000, 1024, .rom⟩ :: cfg.regions } s
    .ok { f with cfg }
  | r => .error (reprStr <| match r with | .fault k => some k | _ => none)

def stop : Result → String
  | .fault k => s!"stopped {reprStr k}"
  | .unsupported a b => s!"stopped unsupported {a.toHex} {b.toHex}"
  | _ => "stopped"

/-- Run while `go` holds, at most `n` instructions. -/
partial def runWhile (go : State → Bool) (n : Nat) (f : Fast) : Except String (Nat × Fast) :=
  if n = 0 || !go f.s then .ok (n, f.flush) else
  match f.step with
  | .ok f => runWhile go (n - 1) f
  | .error r => .error (stop r)

def exact (n : Nat) (f : Fast) : Except String Fast := (runWhile (fun _ => true) n f).map (·.2)

def show_ (l : List Ev) : String := " ".intercalate <| l.map fun
  | .write n a v => s!"{n} {a.toNat} {v.toNat}"
  | .exc n => s!"0 {n} 0"

def blinky (k delay : Nat) (r : List Word) : Except String String := do
  let patch : Mem → Mem := fun m => if delay = 0 then m else Mem.write m .w 0x08000210 (.ofNat 32 delay)
  let f ← start Blinky.image patch ([0x40023830, 0x40020400, 0x40020400].zip r)
  let (left, f) ← runWhile (fun s => s.trace.length < k) 100000000 f
  if left = 0 then throw "stopped without fuel"
  return s!"{show_ f.s.trace} | {f.steps}"

def systick (tail : Nat) (r : List Word) (gaps : List Nat) : Except String String := do
  let f ← start Systick.image id ([0x40023830, 0x40023844, 0x40020400, 0x40020400].zip r)
  let (_, f) ← runWhile (fun s => !s.trace.any (· == .write 4 0xE000E010 7)) 10000 f
  let f ← gaps.foldlM (init := f) fun f g => do
    let f ← exact g f
    if !canTake f.cfg 15 f.s then throw "stopped not taken"
    let f ← (f.enter 15).mapError stop
    let (left, f) ← runWhile (fun s => s.sys.ipsr != 0) 1000 f
    if left = 0 then throw "stopped in the handler"
    return f
  let f ← exact tail f
  return s!"{show_ f.s.trace} | {(f.s.mem.read .w 0x20000004).toNat} | {f.steps}"

/-- Bytes of a word that `tests/embedded/replay.py` packs into one number, `1` first. -/
partial def unpack (n : Nat) (acc : List Byte := []) : List Byte :=
  if n ≤ 1 then acc else unpack (n / 256) (.ofNat 8 n :: acc)

def echo (img : Image) (words : List (List Byte)) : Except String String := do
  let junk : Mem := fun a => .ofNat 8 (a.toNat * 73 + a.toNat / 256 * 151 + 41)
  let cfg := plainBoard img.profile fun a => if img.has a 1 then img.rom a else junk a
  let blob := (words.flatMap (· ++ [0])).toArray
  let m : Mem := fun a => let k := a.toNat - 0x20020008
    if 0x20020008 ≤ a.toNat && k < blob.size then blob[k]! else junk a
  let s : State := { r := fun i => .ofNat 32 (0x9E3779B9 * (i.val + 1)), pc := 0
                     mem := Mem.write m .w 0x20020000 (.ofNat 32 words.length) }
  let .next s := reset cfg s | throw "stopped at reset"
  -- 256 KB of RAM are enough for the program, the arrays of the runner cover those
  let f := Fast.init { cfg with regions := [⟨0, 2048, .rom⟩, ⟨0x20000000, 0x40000, .ram true⟩] } s
  let (left, f) ← runWhile (fun s => (s.mem.read .w 0x20021000).toNat != 1) 1000000 f
  if left = 0 then throw "stopped without fuel"
  let w (a : Word) := (f.s.mem.read .w a).toNat
  let out := (List.range (w 0x20021008)).map fun i => (f.s.mem (.ofNat 32 (0x20021010 + i))).toNat
  return s!"{w 0x20021004} {w 0x20021008} {w 0x2002100C} {" ".intercalate (out.map toString)}"

def main (args : List String) : IO Unit := do
  for l in ← IO.FS.lines args.head! do
    let w := (l.splitOn " ").filter (· ≠ "")
    if w.head! == "echo" then
      let img := if w[1]! == "v6m" then EchoV6m.image else EchoV7m.image
      IO.println (match echo img ((w.drop 2).map fun x => unpack x.toNat!) with | .ok s => s | .error e => e)
      continue
    let x := w.tail.map String.toNat!
    let v (i n : Nat) : List Word := ((x.drop i).take n).map (.ofNat 32)
    let r := match w.head! with
      | "blinky" => blinky x[0]! x[1]! (v 2 3)
      | _ => systick x[0]! (v 1 4) (x.drop 5)
    IO.println (match r with | .ok s => s | .error e => e)
