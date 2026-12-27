import CortexM.Machine.Lemmas

/-!
Kernel-evaluated checks of what the emulator vectors do not reach: devices, VTOR, region
permissions, IT misuse, external exceptions and masks, and a small call with its return.
-/
namespace CortexM.Machine.Tests

/-- Code at 0x08000000, halfwords in order. -/
def rom (ws : List Nat) : Mem :=
  romOfNat 0x08000000 (ws.foldr (fun w n => n * 65536 + w) 0)

def cfg (ws : List Nat) (p : Profile := .v7m) : Config :=
  { profile := p, rom := rom ws, regions :=
      [⟨0x08000000, 0x400, .rom⟩, ⟨0x20000000, 0x1000, .ram false⟩, ⟨0x40000000, 0x1000, .dev⟩,
       ⟨0xE000E000, 0x1000, .dev⟩] }

def init (r0 r1 : Word) : State :=
  { r := fun i => if i = 0 then r0 else if i = 1 then r1 else if i = 13 then 0x20000800
                  else if i = 14 then 0x08000101 else 0
    pc := 0x08000000, mem := fun _ => 0, dev := fun n a => a + BitVec.ofNat 32 n
    sys := { vtor := 0x08000000 } }

def after (n : Nat) (c : Config) (s : State) (f : State → Bool) : Bool :=
  match run c 0x08000100 n s with
  | .done t | .timeout t => f t
  | .halted .. => false

def faults (n : Nat) (c : Config) (s : State) (k : Fault) : Bool :=
  match run c 0x08000100 n s with
  | .halted (.fault j) _ => j == k
  | _ => false

-- Restrict executable memory to one halfword. Only a wide prefix needs another fetch.
private def oneHalf (w : Nat) : Config :=
  { (cfg [w]) with regions := [⟨0x08000000, 2, .rom⟩] }

example : after 1 (oneHalf 0xBF00) (init 0 0) (fun s => s.pc == 0x08000002) = true := by
  decide +kernel
example : faults 1 (oneHalf 0xF042) (init 0 0) (.fetch 0x08000002) = true := by decide +kernel
example : faults 1 (cfg [0xBF00]) { (init 0 0) with pc := 0x08000001 }
    (.fetch 0x08000001) = true := by decide +kernel

-- ITE EQ with Z clear skips ORR.W at +2 as one slot, then executes MOVNE r1, #0.
-- The narrow MOV in IT must preserve Z even though the result is zero.
example : after 3 (cfg [0xBF0C, 0xF042, 0x0202, 0x2100]) (init 0 7)
    (fun s => s.pc == 0x08000008 && s.it == 0 && s.r 2 == 0 && s.r 1 == 0 && !s.f.z)
    = true := by decide +kernel

-- At +2, ADR and LDR literal use aligned PC+4 (+4), while B +0 uses +6.
example : after 2 (cfg [0xBF00, 0xA000]) (init 0 0)
    (fun s => s.r 0 == 0x08000004) = true := by decide +kernel
example : after 2 (cfg [0xBF00, 0x4800, 0x5678, 0x1234]) (init 0 0)
    (fun s => s.r 0 == 0x12345678) = true := by decide +kernel
example : after 2 (cfg [0xBF00, 0xE000]) (init 0 0)
    (fun s => s.pc == 0x08000006) = true := by decide +kernel

-- ldr r2, [r0]; orr r2, r2, #2; str r2, [r0]; strh r2, [r0, #4]
example : after 4 (cfg [0x6802, 0xF042, 0x0202, 0x6002, 0x8082]) (init 0x40000100 0)
    (fun s => s.trace == [.write 4 0x40000100 0x40000102, .write 2 0x40000104 0x102]
      && s.reads == 1) = true := by decide +kernel
-- unaligned word store to a device, store to flash, access outside every region, over the end of RAM
example : faults 1 (cfg [0x6001]) (init 0x40000102 0) (.unaligned 0x40000102) = true := by
  decide +kernel
example : faults 1 (cfg [0x6001]) (init 0x08000010 0) (.access 0x08000010 4 true) = true := by
  decide +kernel
example : faults 1 (cfg [0x6801]) (init 0x30000000 0) (.access 0x30000000 4 false) = true := by
  decide +kernel
example : faults 1 (cfg [0x6801]) (init 0x20000FFE 0) (.access 0x20000FFE 4 false) = true := by
  decide +kernel
-- RAM is not executable here: bx r0
example : faults 2 (cfg [0x4700]) (init 0x20000001 0) (.fetch 0x20000000) = true := by decide +kernel
-- the same unaligned load on both profiles
example : after 1 (cfg [0x6801]) (init 0x20000001 0) (fun _ => true) = true := by decide +kernel
example : faults 1 (cfg [0x6801] .v6m) (init 0x20000001 0) (.unaligned 0x20000001) = true := by
  decide +kernel
-- a word store to VTOR
example : after 1 (cfg [0x6001]) (init 0xE000ED08 0x20000080)
    (fun s => s.sys.vtor == 0x20000080 && s.trace.length == 1) = true := by decide +kernel
-- IT inside IT, a branch that is not last, MOVS Rd, Rm in IT
example : faults 2 (cfg [0xBF04, 0xBF04]) (init 0 0) .unpredictable = true := by decide +kernel
example : faults 2 (cfg [0xBF04, 0x4770]) (init 0 0) .unpredictable = true := by decide +kernel
example : faults 2 (cfg [0xBF08, 0x0001]) (init 0 0) .unpredictable = true := by decide +kernel
-- strex to another address than the ldrex
example : faults 2 (cfg [0xE850, 0x2F00, 0xE840, 0x1301]) (init 0x20000000 0) .unpredictable = true := by
  decide +kernel
-- push {r4, lr}; adds r0, r0, r1; pop {r4, pc}, returning to the stop address
example : after 9 (cfg [0xB510, 0x1840, 0xBD10]) (init 2 3)
    (fun s => s.pc == 0x08000100 && s.r 0 == 5 && s.r 13 == 0x20000800) = true := by decide +kernel

/-- Vector table: every entry goes to 0x08000201. -/
def table (p : Profile := .v7m) : Config :=
  let c := cfg [] p
  { c with rom := fun a => BitVec.ofNat 8 (0x08000201 >>> (8 * (a.toNat % 4)))
           prio := fun n => if n < 4 then n - 4 else if n = 15 then 0x40 else 0x80 }

def takes (n : Nat) (s : State) (f : State → Bool) : Bool :=
  match takeException (table) n s with
  | some (.next t) => f t
  | _ => false

-- SysTick from Thread mode, then a more urgent one is refused, a less urgent state is preempted
example : takes 15 (init 1 2) (fun t => t.pc == 0x08000200 && t.r 14 == 0xFFFFFFF9 && t.sys.ipsr == 15
    && t.r 13 == 0x200007E0 && t.trace == [.exc 15] && !canTake table 16 t && canTake table 3 t)
    = true := by decide +kernel
example : takes 16 (init 1 2) (fun t => takes 15 t fun u => u.r 14 == 0xFFFFFFF1 && u.sys.active == [15, 16])
    = true := by decide +kernel
-- masks
example : canTake table 15 { init 0 0 with sys := { primask := true } } = false := by decide +kernel
example : canTake table 15 { init 0 0 with sys := { basepri := 0x40 } } = false := by decide +kernel
example : canTake table 15 { init 0 0 with sys := { basepri := 0x41 } } = true := by decide +kernel
example : canTake table 3 { init 0 0 with sys := { primask := true } } = true := by decide +kernel
example : canTake table 3 { init 0 0 with sys := { faultmask := true } } = false := by decide +kernel

/-- Entry and return restore the interrupted state, here with an 8-byte alignment pad and an IT
block in progress. -/
example : (let s := { init 7 8 with it := 0x0C, f := { n := true, c := true }, q := true, pc := 0x08000044 }
    let s := s.setR 13 0x200007FC
    takes 15 s fun t => t.r 13 == 0x200007D8 && match bxTo table (t.r 14) (t.setR 0 99) with
      | .next u => (List.range 15).all (fun k => let i := reg k; u.r i == s.r i) && u.pc == s.pc && u.it == s.it
          && u.f == s.f && u.q == s.q && u.sys == s.sys
      | _ => false) = true := by decide +kernel

end CortexM.Machine.Tests
