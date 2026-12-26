import CortexM.Machine.Runner

/-!
Test driver of the machine model.

* `thumb accept v6m|v7m FILE`: one hexadecimal instruction word per line (16-bit words below 10000),
  prints a line of 0 and 1.
* `thumb replay FILE`: vectors from tests/machine, prints `form profile vectors agreed` per form.
* `thumb bench N`: about N instructions of a small loop with loads, stores, calls and branches.
-/
open CortexM.Machine

def hexNat (s : String) : Nat := s.foldl (init := 0) fun n c =>
  16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)

def words (s : String) : Array String := ((s.splitOn " ").filter (· ≠ "")).toArray

def profOf (s : String) : Profile := if s == "v6m" then .v6m else .v7m

/-- The test pattern of memory, the same in the generator. -/
def pat (a : Word) : Byte := let n := a.toNat; .ofNat 8 (n * 73 + n / 256 * 151 + n / 8 * 29 + 41)

def ramBase : Nat := 0x20000000
def ramSize : Nat := 0x1000

/-- One vector. See tests/machine/vectors.py for the fields. -/
def replay (l : String) : IO (String × String × Option String) := do
  let w := words l
  let form := w[0]!; let prof := w[1]!
  let x := (w.extract 2 w.size).map hexNat
  let romBase := x[0]!; let steps := x[1]!; let pc := x[2]!; let nc := x[3]!
  let code := x.extract 4 (4 + nc)
  let y := x.extract (4 + nc) x.size
  -- before: r0-r12 sp lr xpsr control primask basepri faultmask spOther ipsr
  let b (i : Nat) := y[i]!
  let bw (i : Nat) : Word := .ofNat 32 (b i)
  let rom : Mem := fun a =>
    let k := a.toNat - pc
    if pc ≤ a.toNat && k < 2 * nc then .ofNat 8 (code[k / 2]! >>> (8 * (k % 2)))
    else if a.toNat - romBase < 64 then
      -- vector table: exception n goes to ROM + 0x100 + 4n
      .ofNat 8 ((romBase + 0x101 + (a.toNat - romBase) / 4 * 4) >>> (8 * (a.toNat % 4)))
    else pat a
  let cfg : Config := { profile := profOf prof, rom, regions :=
    [⟨.ofNat 32 romBase, 0x1000, .rom⟩, ⟨.ofNat 32 ramBase, ramSize, .ram false⟩] }
  let xp := bw 15
  let ipsr := b 21
  let s0 : State := {
    r := fun i => if i.val < 15 then bw i.val else 0, pc := .ofNat 32 pc
    f := flagsOf xp, q := xp.getLsbD 27, it := xp.extractLsb' 10 6 ++ xp.extractLsb' 25 2, mem := pat
    sys := { ipsr, spOther := bw 20, spsel := (bw 16).getLsbD 1, npriv := (bw 16).getLsbD 0
             primask := b 17 == 1, basepri := .ofNat 8 (b 18), faultmask := b 19 == 1
             active := if ipsr = 0 then [] else [ipsr], vtor := .ofNat 32 romBase } }
  -- after: kind, then the same 22 with pc after lr, then changed bytes
  let kind := b 22
  let e (i : Nat) := b (23 + i)
  let nmem := e 23
  -- RAM bytes before that differ from the pattern
  let n0 := e (24 + 2 * nmem)
  let mem0 := (List.range n0).map fun k => (e (25 + 2 * nmem + 2 * k), e (26 + 2 * nmem + 2 * k))
  let init : Mem := fun a => match mem0.find? (·.1 = a.toNat) with
    | some p => .ofNat 8 p.2
    | none => pat a
  let mut r : Result := .next { s0 with mem := init }
  for _ in [0:steps] do
    match r with
    | .next t => r := step cfg t
    | _ => break
  let bad (m : String) := return (form, prof, some s!"{m}: {l}")
  let cmp (s : State) : IO (String × String × Option String) := do
    for i in [0:15] do
      if (s.r (Fin.ofNat 16 i)).toNat ≠ e i then
        return ← bad s!"r{i} is {(s.r (Fin.ofNat 16 i)).toHex}"
    if s.pc.toNat ≠ e 15 then return ← bad s!"pc is {s.pc.toHex}"
    let xp := (s.xpsr false).toNat
    if xp ≠ e 16 then return ← bad s!"xpsr is {(s.xpsr false).toHex}"
    let sys := #[(if s.sys.spsel then 2 else 0) + s.sys.npriv.toNat, s.sys.primask.toNat,
      s.sys.basepri.toNat, s.sys.faultmask.toNat, s.sys.spOther.toNat, s.sys.ipsr]
    for i in [0:6] do
      if sys[i]! ≠ e (17 + i) then return ← bad s!"system register {i} is {sys[i]!}"
    let mut exp : Array Nat := Array.replicate ramSize 256
    for k in [0:nmem] do exp := exp.set! (e (24 + 2 * k) - ramBase) (e (25 + 2 * k))
    for k in [0:ramSize] do
      let a := BitVec.ofNat 32 (ramBase + k)
      let want := if exp[k]! = 256 then (init a).toNat else exp[k]!
      if (s.mem a).toNat ≠ want then return ← bad s!"byte {a.toHex} is {(s.mem a).toHex}"
    return (form, prof, none)
  -- kinds: 0 next, 1 any fault, 2 SVC, 3 BKPT, 4 UDF. For 2 to 4 `e 0` is the immediate.
  match kind, r with
  | 0, .next s => cmp s
  | 1, .fault k => match k with
    | .undefined _ | .unpredictable => bad "wrong fault"
    | _ => return (form, prof, none)
  | 2, .host (.svc n) t => if n = e 0 ∧ t.pc.toNat = e 1 then return (form, prof, none) else bad "svc"
  | 3, .host (.bkpt n) t => if n = e 0 ∧ t.pc.toNat = e 1 then return (form, prof, none) else bad "bkpt"
  | 4, .fault (.undefined n) => if n = e 0 then return (form, prof, none) else bad "udf"
  -- SVC as an exception: the state after entry
  | 5, .host (.svc n) t => if n ≠ code[nc - 1]! % 256 then bad "svc number" else match enterException cfg 11 t with
    | .next t => cmp t
    | _ => bad "entry"
  | _, .next _ => bad "went on"
  | _, .fault k => bad s!"fault {repr k}"
  | _, .unsupported .. => bad "unsupported"
  | _, .host .. => bad "host call"

def replayFile (f : String) : IO UInt32 := do
  let h ← IO.FS.Handle.mk f .read
  let mut tab : Array (String × String × Nat × Nat) := #[]
  let mut fails := 0
  repeat
    let l := (← h.getLine).trimAscii.toString
    if l.isEmpty then break
    let (form, prof, err) ← replay l
    let ok := if err.isNone then 1 else 0
    if let some m := err then
      fails := fails + 1
      if fails ≤ 40 then IO.eprintln s!"{m}"
    match tab.findIdx? fun t => t.1 == form && t.2.1 == prof with
    | some i => tab := tab.modify i fun (a, b, n, k) => (a, b, n + 1, k + ok)
    | none => tab := tab.push (form, prof, 1, ok)
  for (a, b, n, k) in tab do IO.println s!"{a} {b} {n} {k}"
  IO.eprintln s!"{fails} disagreements"
  return if fails = 0 then 0 else 1

def accept (p : Profile) (f : String) : IO UInt32 := do
  let mut out := ""
  for l in ← IO.FS.lines f do
    let n := hexNat l.trimAscii.toString
    let r := if n < 0x10000 then
        if isWide (.ofNat 16 n) then none else decode p (.ofNat 16 n) 0
      else decode p (.ofNat 16 (n >>> 16)) (.ofNat 16 n)
    out := out.push (if r.isSome then '1' else '0')
  IO.println out
  return 0

/-- Nested loop that stores to and loads from a 256-byte buffer and calls a leaf function. -/
def benchCode : Array Nat := #[
  0x2100,          -- 0: movs r1, #0
  0x22FF,          -- 2: loop: movs r2, #255
  0x5C43,          -- 4: inner: ldrb r3, [r0, r1]
  0x189B,          -- 6: adds r3, r3, r2
  0x5443,          -- 8: strb r3, [r0, r1]
  0xF000, 0xF805,  -- a: bl leaf
  0x3A01,          -- e: subs r2, #1
  0xD1F8,          -- 10: bne inner
  0x3101,          -- 12: adds r1, #1
  0xE7F5,          -- 14: b loop
  0xBF00,          -- 16: nop
  0xB510,          -- 18: leaf: push {r4, lr}
  0x461C,          -- 1a: mov r4, r3
  0xB2C9,          -- 1c: uxtb r1, r1
  0xBD10]          -- 1e: pop {r4, pc}

def bench (n : Nat) : IO UInt32 := do
  let rom : Mem := fun a => .ofNat 8 (benchCode.getD (a.toNat / 2) 0 >>> (8 * (a.toNat % 2)))
  let cfg : Config := { rom, regions := [⟨0, 32, .rom⟩, ⟨.ofNat 32 ramBase, 0x20000, .ram false⟩] }
  let s : State := { r := fun i => if i = 13 then 0x20020000 else if i = 0 then 0x20000000 else 0
                     pc := 0, mem := fun _ => 0 }
  let t0 ← IO.monoMsNow
  let (f, r) := (Fast.init cfg s).run 0xFFFFFFFE n
  IO.println s!"{f.steps} instructions, halted {r.isSome}, r3 = {(f.s.r 3).toHex}"
  IO.println s!"{(← IO.monoMsNow) - t0} ms"
  return 0

def main (a : List String) : IO UInt32 :=
  match a with
  | ["accept", p, f] => accept (profOf p) f
  | ["replay", f] => replayFile f
  | ["bench", n] => bench n.toNat!
  | _ => do IO.eprintln "thumb accept v6m|v7m FILE | replay FILE | bench N"; return 2
