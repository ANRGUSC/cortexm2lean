import Lean.Environment
import CortexM.Machine.Aapcs
import CortexM.Machine.Runner
/-!
Runs the calls of a case file on an imported image and prints each outcome:
`replay IMAGE_MODULE CONTRACT_MODULE CONTRACT_NAME CASES`, with the compiled modules on `LEAN_PATH`.

The image, its signature and the contract are read from those modules, and the call starts in
`entryState`, the state of the proofs. The first line of CASES lists the addresses of all imported
instructions, each of which must decode. Every other line is a call (see `tools/cohort/run.py`).
-/
open Lean CortexM.Machine CC2Lean

def hexNat (s : String) : Nat := s.foldl (init := 0) fun n c =>
  16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)

def hexBytes (s : String) : List Byte :=
  let d := s.toList.toArray.map fun c => if c.isDigit then c.toNat - 48 else c.toNat - 87
  (List.range (d.size / 2)).map fun i => .ofNat 8 (16 * d[2 * i]! + d[2 * i + 1]!)

def toHex (b : ByteArray) : String := Id.run do
  let dig := "0123456789abcdef".toList.toArray
  let mut s := ""
  for x in b do s := (s.push dig[x.toNat / 16]!).push dig[x.toNat % 16]!
  return s

/-- What memory holds where the call places nothing, as in tools/cohort/calls.py. -/
def junk (a : Word) : Byte := let n := a.toNat; .ofNat 8 (n * 73 + n / 256 * 151 + 41)

def describe : Result → String
  | .next _ => "next"
  | .fault k => (toString (repr k)).replace " " "_" |>.replace "\n" ""
  | .unsupported a b => s!"unsupported_{a.toHex}_{b.toHex}"
  | .host h _ => (toString (repr h)).replace " " "_"

/-- Decoded instructions by halfword from the first one on. `Fast.init` makes such a table for one
region only and does not record stores of other instructions, so the replay brings its own. -/
def table (img : Image) (at_ : Array Nat) : Except String (Nat × Array (Option (Instr × Word))) := do
  let lo := at_.foldl min (at_.getD 0 0); let hi := at_.foldl max 0
  let h (a : Nat) : BitVec 16 := let a : Word := .ofNat 32 a; img.rom (a + 1) ++ img.rom a
  let mut t := Array.replicate ((hi - lo) / 2 + 1) none
  for a in at_ do
    let w := isWide (h a)
    match decode img.profile (h a) (if w then h (a + 2) else 0) with
    | some i => t := t.set! ((a - lo) / 2) (some (i, if w then 4 else 2))
    | none => throw s!"undecoded {(BitVec.ofNat 32 a).toHex}"
  return (lo, t)

/-- Run to `stop`. Stops with an error at an address that was not imported as an instruction. -/
partial def go (f : Fast) (stop : Word) (fuel : Nat) : Fast × String :=
  if f.s.pc == stop then (f.flush, "return") else
  if fuel == 0 then (f.flush, "timeout") else
  let k := f.s.pc.toNat - f.base
  if f.s.pc.toNat < f.base || k % 2 = 1 || ((f.code[k / 2]?).bind id).isNone then (f.flush, s!"not_imported_{f.s.pc.toHex}") else
  match f.step with
  | .ok f => go f stop (fuel - 1)
  | .error r => (f.flush, describe r)

/-- The clauses of `Exit` that can fail in a run whose memory map holds only the call. -/
def broken (g : Signature) (c : Contract) (i : In) (l : Layout) (s s' : State) : List String :=
  let o := outcome g i l s'
  let same (w : Param) (a b : List (List Byte)) : List (List Byte) × List (List Byte) × Bool := match w, a, b with
    | .region w, x :: a, y :: b => (a, b, w || x == y)
    | _, a, b => (a, b, true)
  let kept := (g.params.foldl (init := (i.regions, o.regions, true)) fun (a, b, ok) p =>
    let (a, b, k) := same p a b; (a, b, ok && k)).2.2
  (if (List.range 14).all fun k => (4 ≤ k && k ≤ 11 || k == 13) → s'.r (Fin.ofNat 16 k) == s.r (Fin.ofNat 16 k)
    then [] else ["saved"]) ++
  (if s'.it == 0 && s'.sys == s.sys && s'.trace == s.trace && s'.reads == s.reads then [] else ["system"]) ++
  (match g.result with
    | some (n, sg) => if n < 4 && s'.r 0 != extend n sg o.ret then ["extended"] else []
    | none => []) ++
  (if kept then [] else ["region"]) ++ (if c.post i o then [] else ["post"])

def call (img : Image) (tab : Nat × Array (Option (Instr × Word))) (g : Signature) (c : Contract) (line : String) : IO String := do
  let w := (line.splitOn " ").toArray
  let list (s : String) : List String := if s == "-" then [] else s.splitOn ","
  let word (s : String) : Word := .ofNat 32 (hexNat s)
  let regs := (list w[0]!).toArray.map word
  let nzcv := hexNat w[1]!
  let l : Layout := { sp := word w[2]!, ret := word w[3]!, addrs := (list w[5]!).map word }
  let i : In := ⟨(list w[4]!).map fun s => .ofNat 64 (hexNat s), (list w[6]!).map fun s => if s == "." then [] else hexBytes s⟩
  unless c.pre i do return "pre"
  unless decide (Fits img g i l) do return "fits"
  let cfg := callConfig img g i l
  let s := entryState img g i l (fun k => regs[k.val]?.getD 0)
    ⟨nzcv.testBit 3, nzcv.testBit 2, nzcv.testBit 1, nzcv.testBit 0⟩ junk
  let ram := Ram.ofMem cfg s.mem
  let f : Fast := { cfg, base := tab.1, code := tab.2, ram, s := { s with mem := ram.get } }
  let (f, exit) := go f l.ret 20000000
  let t := f.s
  let win := (l.regions i ++ [l.stack g] ++ img.data.map Chunk.range).map fun (a, n) =>
    let ram := (f.ram.parts.find? fun p => p.1 ≤ a && a + n ≤ p.1 + p.2.size)
    match ram with
    | some p => toHex (p.2.extract (a - p.1) (a - p.1 + n))
    | none => ""
  let rs := (List.range 15).map fun k => (t.r (Fin.ofNat 16 k)).toHex
  let bad := if exit == "return" then broken g c i l s t else []
  return " ".intercalate [exit, toString f.steps, ",".intercalate rs,
    toString (8 * t.f.n.toNat + 4 * t.f.z.toNat + 2 * t.f.c.toNat + t.f.v.toNat), ",".intercalate win,
    if bad.isEmpty then "ok" else ",".intercalate bad]

unsafe def main (a : List String) : IO UInt32 := do
  let [im, cm, cn, file] := a | do IO.eprintln "replay IMAGE_MODULE CONTRACT_MODULE CONTRACT_NAME CASES"; return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := im.toName }, { module := cm.toName }] {}
  let get (α) (ty n : Name) : IO α := IO.ofExcept (env.evalConstCheck α {} ty n)
  let img ← get Image ``Image (im.toName ++ `image)
  let g ← get Signature ``Signature (im.toName ++ `signature)
  let c ← get Contract ``Contract cn.toName
  let lines := (← IO.FS.lines file).filter (· ≠ "")
  let tab ← match table img ((lines[0]!.splitOn " ").toArray.map hexNat) with
    | .ok t => pure t
    | .error e => IO.println e; return 1
  for l in lines.toList.drop 1 do IO.println (← call img tab g c l)
  return 0
