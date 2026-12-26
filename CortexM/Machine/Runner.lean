import CortexM.Machine.Exec

/-!
Fast execution for tests, not for proofs. It calls the same `issue` and `step` as the proofs do,
keeps decoded ROM instructions in a table, and now and then replaces the chain of memory and
register updates by arrays.
-/
namespace CortexM.Machine

/-- The bytes an instruction may write: start and length. -/
def Instr.storeRange (i : Instr) (s : State) : Option (Word × Nat) :=
  match i with
  | .str sz _ a => some (a.ea s, sz.bytes)
  | .strd _ _ a => some (a.ea s, 8)
  | .stm rn _ db rs =>
    let n := 4 * rs.length
    some (if db then s.r rn - BitVec.ofNat 32 n else s.r rn, n)
  | .strex sz _ _ rn d => some (s.r rn + d, sz.bytes)
  | _ => none

/-- An image of RAM in arrays, one per `ram` region. -/
structure Ram where
  parts : Array (Nat × ByteArray)

def Ram.get (m : Ram) (a : Word) : Byte :=
  let n := a.toNat
  match m.parts.find? fun p => p.1 ≤ n && n < p.1 + p.2.size with
  | some p => BitVec.ofNat 8 (p.2.get! (n - p.1)).toNat
  | none => 0

def Ram.set (m : Ram) (a : Nat) (v : Byte) : Ram := Id.run do
  let mut m := m
  for k in [0:m.parts.size] do
    let (b, d) := m.parts[k]!
    if b ≤ a && a < b + d.size then
      m := ⟨m.parts.set! k (0, .empty)⟩
      m := ⟨m.parts.set! k (b, d.set! (a - b) (UInt8.ofNat v.toNat))⟩
  return m

def Ram.ofMem (cfg : Config) (m : Mem) : Ram :=
  ⟨(cfg.regions.filterMap fun g => match g.kind with
    | .ram _ => some (g.base.toNat, Id.run do
        let mut d := ByteArray.emptyWithCapacity g.size
        for i in [0:g.size] do d := d.push (UInt8.ofNat (m (g.base + BitVec.ofNat 32 i)).toNat)
        return d)
    | _ => none).toArray⟩

structure Fast where
  cfg : Config
  /-- Decoded instruction per halfword of the first ROM region. -/
  base : Nat
  code : Array (Option (Instr × Word))
  ram : Ram
  dirty : Array (Nat × Nat) := #[]
  s : State
  steps : Nat := 0

def Fast.init (cfg : Config) (s : State) : Fast :=
  let (b, n) := match cfg.regions.find? (·.kind == .rom) with
    | some g => (g.base.toNat, g.size / 2)
    | none => (0, 0)
  let dec (k : Nat) : Option (Instr × Word) :=
    let w (i : Nat) : BitVec 16 :=
      let a := BitVec.ofNat 32 (b + 2 * i); cfg.rom (a + 1) ++ cfg.rom a
    if isWide (w k) then if k + 1 < n then (decode cfg.profile (w k) (w (k + 1))).map (·, 4) else none
    else (decode cfg.profile (w k) 0).map (·, 2)
  let ram := Ram.ofMem cfg s.mem
  { cfg, base := b, code := (Array.range n).map dec, ram, s := { s with mem := ram.get } }

/-- Replace update chains by arrays. -/
def Fast.flush (f : Fast) : Fast :=
  let regs := (Array.range 16).map fun i => f.s.r (Fin.ofNat 16 i)
  let r : Reg → Word := fun i => regs[i.val]!
  if f.dirty.isEmpty then { f with s := { f.s with r } } else
  let ram := f.dirty.foldl (init := f.ram) fun m (a, n) =>
    (List.range n).foldl (init := m) fun m i => m.set (a + i) (f.s.mem (BitVec.ofNat 32 (a + i)))
  { f with s := { f.s with r, mem := ram.get }, ram, dirty := #[] }

/-- One instruction, and the new machine if it went on. -/
@[inline] def Fast.step (f : Fast) : Except Result Fast :=
  let s := f.s
  let k := s.pc.toNat - f.base
  let (r, w) := match (if s.pc.toNat < f.base || k % 2 = 1 then none else f.code[k / 2]?) with
    | some (some (i, len)) => (issue f.cfg i len s, i.storeRange s)
    | _ => (Machine.step f.cfg s, none)
  match r with
  | .next t =>
    let f := { f with s := t, steps := f.steps + 1
                      dirty := match w with | some (a, n) => f.dirty.push (a.toNat, n) | none => f.dirty }
    .ok (if f.steps % 32 = 0 then f.flush else f)
  | r => .error r

/-- As `run`: the result of the instruction that did not go on, or `none` at `stop` or without fuel. -/
partial def Fast.run (f : Fast) (stop : Word) (fuel : Nat) : Fast × Option Result :=
  if fuel = 0 || f.s.pc == stop then (f.flush, none) else
  match f.step with
  | .ok f => f.run stop (fuel - 1)
  | .error r => (f.flush, some r)

/-- Exception entry from outside. -/
def Fast.enter (f : Fast) (n : Nat) : Except Result Fast :=
  match enterException f.cfg n f.s with
  | .next t =>
    let a := (f.s.r 13).toNat - 36
    .ok (Fast.flush { f with s := t, dirty := f.dirty.push (a, 36) })
  | r => .error r

end CortexM.Machine
