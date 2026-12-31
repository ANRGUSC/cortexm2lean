import CortexM.Prove.Loop
/-!
Runs through the body of a called routine as a computation of its own.

A library routine that is linked into many images is the same list of instructions in each of them, at another address. `srun` runs such a
list on eight registers, the flags and a few words on the stack, with positions relative to its start. What is proved about `srun` holds for
every image that has this code (`sound`): there the run from a state of `WP` reaches the state that `srun` gives.
-/
namespace CortexM.Prove
open CortexM.Machine

/-- r0 to r6, three words from the stack pointer on, and the flags. -/
structure Small where
  (r0 r1 r2 r3 r4 r5 r6 : Word)
  (s0 s1 s2 : Word)
  f : Flags

def Small.get (s : Small) (i : Reg) : Option Word :=
  match i with
  | 0 => some s.r0 | 1 => some s.r1 | 2 => some s.r2 | 3 => some s.r3 | 4 => some s.r4 | 5 => some s.r5 | 6 => some s.r6 | _ => none
def Small.set (s : Small) (i : Reg) (v : Word) : Option Small :=
  match i with
  | 0 => some { s with r0 := v } | 1 => some { s with r1 := v } | 2 => some { s with r2 := v } | 3 => some { s with r3 := v }
  | 4 => some { s with r4 := v } | 5 => some { s with r5 := v } | 6 => some { s with r6 := v } | _ => none
def Small.slot (s : Small) (d : Word) : Option Word :=
  match d with
  | 0#32 => some s.s0 | 4#32 => some s.s1 | 8#32 => some s.s2 | _ => none
def Small.setSlot (s : Small) (d v : Word) : Option Small :=
  match d with
  | 0#32 => some { s with s0 := v } | 4#32 => some { s with s1 := v } | 8#32 => some { s with s2 := v } | _ => none
def Small.op (s : Small) : Opnd → Option (Word × Bool)
  | .imm v c => some (v, c.getD s.f.c)
  | .r i => (s.get i).map (·, s.f.c)
  | .sh i t n => (s.get i).map fun x => (t.val x n s.f.c, t.carry x n s.f.c)

/-- One instruction of two bytes at position `k`. `none` for what the bodies of such routines don't need. -/
def sstep (i : Instr) (k : Word) (s : Small) : Option (Word × Small) :=
  match i with
  | .alu op sf rd rn o => do
    let a ← s.get rn; let (b, c) ← s.op o
    let t ← s.set rd (op.val a b s.f.c)
    some (k + 2, { t with f := if sf then op.flags s.f a b c else s.f })
  | .mov sf rd o => do
    let (b, c) ← s.op o; let t ← s.set rd b
    some (k + 2, { t with f := if sf then logicFlags s.f c b else s.f })
  | .test op rn o => do
    let a ← s.get rn; let (b, c) ← s.op o
    some (k + 2, { s with f := op.flags s.f a b c })
  | .shift t sf rd rn rm => do
    let a ← s.get rn; let b ← s.get rm
    let v := t.val a (b.toNat % 256) s.f.c
    let u ← s.set rd v
    some (k + 2, { u with f := if sf then logicFlags s.f (t.carry a (b.toNat % 256) s.f.c) v else s.f })
  | .ldr .w _ rt (.off 13 d) => do let v ← s.slot d; let t ← s.set rt v; some (k + 2, t)
  | .str .w rt (.off 13 d) => do let v ← s.get rt; let t ← s.setSlot d v; some (k + 2, t)
  | .b c d => some (if c.holds s.f then k + 4 + d else k + 2, s)
  | _ => none

/-- `n` instructions of `code`, a list with one entry for every two bytes. -/
def srun (code : List (Option Instr)) : Nat → Word × Small → Option (Word × Small)
  | 0, x => some x
  | n + 1, (k, s) => do
    let i ← (code[k.toNat / 2]?).join
    if k.toNat % 2 = 0 then srun code n (← sstep i k s) else none

theorem srun_add {code m n x y z} (h1 : srun code m x = some y) (h2 : srun code n y = some z) : srun code (m + n) x = some z := by
  induction m generalizing x with
  | zero => simp only [srun, Option.some.injEq] at h1; subst h1; simpa using h2
  | succ m ih =>
    obtain ⟨k, s⟩ := x
    rw [Nat.succ_add]
    simp only [srun] at h1 ⊢
    by_cases he : k.toNat % 2 = 0
    · simp only [he, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 ⊢
      obtain ⟨i, hi, w, hw, h⟩ := h1
      exact ⟨i, hi, w, hw, ih h⟩
    · simp [he] at h1

/-- The run gets from `x` to `y`. -/
def To (code : List (Option Instr)) (x y : Word × Small) : Prop := ∃ n, srun code n x = some y
theorem To.trans {code x y z} (h1 : To code x y) (h2 : To code y z) : To code x z :=
  let ⟨m, a⟩ := h1; let ⟨n, b⟩ := h2; ⟨m + n, srun_add a b⟩
theorem To.refl {code x} : To code x x := ⟨0, rfl⟩
theorem To.go {code x y z} (n : Nat) (h1 : srun code n x = some y) (h2 : To code y z) : To code x z := To.trans ⟨n, h1⟩ h2
/-- A branch with a known outcome. -/
theorem To.br {code c d k s z} (b : Bool) (hi : code[k.toNat / 2]? = some (some (.b c d))) (he : k.toNat % 2 = 0) (hc : c.holds s.f = b)
    (h : To code (bif b then k + 4 + d else k + 2, s) z) : To code (k, s) z := by
  refine To.go 1 ?_ h
  have e : sstep (.b c d) k s = some (bif b then k + 4 + d else k + 2, s) := by
    simp only [sstep, hc]; cases b <;> rfl
  simp only [srun, hi, he, Option.join_some, Option.bind_eq_bind, Option.bind_some, e]
  rfl

/-! ### The same run in an image -/

/-- The image has `code` at `t`. -/
def HasCode (img : Image) (t : Word) (code : List (Option Instr)) : Prop :=
  ∀ k i, code[k]? = some (some i) → instr img (t + BitVec.ofNat 32 (2 * k)) = some (i, 2)

variable {E : Env} {img : Image} {G : List Seg} {C : List Mm} {Q : (Reg → Word) → List Mm → Prop}

/-- The registers of a state of `srun`, with the others as given. -/
def Small.regs (s : Small) (a7 a8 a9 a10 a11 a12 sp a14 a15 : Word) : Reg → Word :=
  Prove.regs s.r0 s.r1 s.r2 s.r3 s.r4 s.r5 s.r6 a7 a8 a9 a10 a11 a12 sp a14 a15
/-- The contents of the stack segment with the three words at `o`. -/
def Small.mem (s : Small) (o : Nat) (c : Mm) : Mm := .wr (o + 8) .w s.s2 (.wr (o + 4) .w s.s1 (.wr o .w s.s0 c))

section
variable {s t : Small} {i : Reg} {v : Word} {a7 a8 a9 a10 a11 a12 sp a14 a15 : Word}
theorem Small.get_ne (h : s.get i = some v) : i ≠ 13 ∧ i ≠ 15 := by
  constructor <;> (rintro rfl; simp [Small.get] at h)
theorem Small.get_regs (h : s.get i = some v) : s.regs a7 a8 a9 a10 a11 a12 sp a14 a15 i = v := by
  rcases reg_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exact Option.some.inj h) | (exact absurd h (by simp [Small.get]))
theorem Small.set_ne (h : s.set i v = some t) : i ≠ 13 ∧ i ≠ 15 := by
  constructor <;> (rintro rfl; simp [Small.set] at h)
theorem Small.set_regs (h : s.set i v = some t) :
    upd (s.regs a7 a8 a9 a10 a11 a12 sp a14 a15) i v = t.regs a7 a8 a9 a10 a11 a12 sp a14 a15 ∧ t.f = s.f ∧
      t.s0 = s.s0 ∧ t.s1 = s.s1 ∧ t.s2 = s.s2 := by
  rcases reg_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (cases h; refine ⟨?_, rfl, rfl, rfl, rfl⟩
       first | exact upd0 .. | exact upd1 .. | exact upd2 .. | exact upd3 .. | exact upd4 .. | exact upd5 .. | exact upd6 ..)
    | (exact absurd h (by simp [Small.set]))
end

end CortexM.Prove
