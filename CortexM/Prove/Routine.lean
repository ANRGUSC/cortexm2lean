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


theorem Small.op_ok {s : Small} {o : Opnd} {b : Word} {c : Bool} {a7 a8 a9 a10 a11 a12 sp a14 a15 pc : Word} (h : s.op o = some (b, c)) :
    oval o (s.regs a7 a8 a9 a10 a11 a12 sp a14 a15) pc s.f.c = b ∧ ocar o (s.regs a7 a8 a9 a10 a11 a12 sp a14 a15) pc s.f.c = c := by
  cases o with
  | imm v x =>
    simp only [Small.op, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases x <;> exact ⟨rfl, rfl⟩
  | r i =>
    simp only [Small.op, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨x, hx, rfl, rfl⟩ := h
    refine ⟨?_, rfl⟩
    simp only [oval, gt, ite_eq_right (Small.get_ne hx).2]; exact Small.get_regs hx
  | sh i t n =>
    simp only [Small.op, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨x, hx, rfl, rfl⟩ := h
    simp only [oval, ocar, gt, ite_eq_right (Small.get_ne hx).2, Small.get_regs hx, and_self]

theorem Small.slot_ok {s : Small} {d v : Word} {o : Nat} {c : Mm} (h : s.slot d = some v) :
    (s.mem o c).load .w (o + d.toNat) = v ∧ d.toNat + 4 ≤ 12 ∧ d.toNat % 4 = 0 := by
  unfold Small.slot at h
  split at h
  · cases h
    refine ⟨?_, by decide, by decide⟩
    rw [Mm.load_eq, Small.mem, rdf_wr_ne (by simp), rdf_wr_ne (by simp)]
    exact rdf_wr_same ..
  · cases h
    refine ⟨?_, by decide, by decide⟩
    rw [Mm.load_eq, Small.mem, rdf_wr_ne (by simp)]
    exact rdf_wr_same ..
  · cases h
    refine ⟨?_, by decide, by decide⟩
    rw [Mm.load_eq, Small.mem]
    exact rdf_wr_same ..
  · cases h

theorem word_in {p j : Nat} {v : Word} {m : Mm} (h : p ≤ j ∧ j < p + 4) : (Mm.wr p .w v m).get j = v.extractLsb' (8 * (j - p)) 8 :=
  ite_eq_left h
theorem word_out {p j : Nat} {v : Word} {m : Mm} (h : ¬ (p ≤ j ∧ j < p + 4)) : (Mm.wr p .w v m).get j = m.get j := ite_eq_right h

theorem Small.setSlot_ok {s t : Small} {d v : Word} {o : Nat} {c : Mm} (h : s.setSlot d v = some t) :
    (∀ j, (Mm.wr (o + d.toNat) .w v (s.mem o c)).get j = (t.mem o c).get j) ∧ d.toNat + 4 ≤ 12 ∧ d.toNat % 4 = 0 ∧ t.f = s.f ∧
      ∀ a7 a8 a9 a10 a11 a12 sp a14 a15, t.regs a7 a8 a9 a10 a11 a12 sp a14 a15 = s.regs a7 a8 a9 a10 a11 a12 sp a14 a15 := by
  have key : ∀ (p : Nat) (x y z w : Word), (p = 0 ∧ x = v ∧ y = s.s1 ∧ z = s.s2) ∨ (p = 4 ∧ x = s.s0 ∧ y = v ∧ z = s.s2) ∨ (p = 8 ∧ x = s.s0 ∧ y = s.s1 ∧ z = v) →
      ∀ j, (Mm.wr (o + p) .w v (s.mem o c)).get j = (Mm.wr (o + 8) .w z (.wr (o + 4) .w y (.wr o .w x c))).get j := by
    intro p x y z _ hp j
    simp only [Small.mem]
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rw [Nat.add_zero]
      by_cases h1 : o ≤ j ∧ j < o + 4
      · rw [word_in h1, word_out (by omega), word_out (by omega), word_in h1]
      · rw [word_out h1]
        by_cases h2 : o + 8 ≤ j ∧ j < o + 8 + 4
        · rw [word_in h2, word_in h2]
        · rw [word_out h2, word_out h2]
          by_cases h3 : o + 4 ≤ j ∧ j < o + 4 + 4
          · rw [word_in h3, word_in h3]
          · rw [word_out h3, word_out h3, word_out h1, word_out h1]
    · by_cases h1 : o + 4 ≤ j ∧ j < o + 4 + 4
      · rw [word_in h1, word_out (by omega), word_in h1]
      · rw [word_out h1]
        by_cases h2 : o + 8 ≤ j ∧ j < o + 8 + 4
        · rw [word_in h2, word_in h2]
        · rw [word_out h2, word_out h2, word_out h1, word_out h1]
    · by_cases h1 : o + 8 ≤ j ∧ j < o + 8 + 4
      · rw [word_in h1, word_in h1]
      · rw [word_out h1, word_out h1, word_out h1]
  unfold Small.setSlot at h
  split at h
  · cases h; exact ⟨key 0 _ _ _ 0 (.inl ⟨rfl, rfl, rfl, rfl⟩), by decide, by decide, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  · cases h; exact ⟨key 4 _ _ _ 0 (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)), by decide, by decide, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  · cases h; exact ⟨key 8 _ _ _ 0 (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩)), by decide, by decide, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  · cases h

theorem same_set {C : List Mm} {j : Nat} {a b : Mm} (h : ∀ i, a.get i = b.get i) : Same (C.set j a) (C.set j b) := by
  have r : ∀ C : List Mm, Same C C := by
    intro C; induction C with
    | nil => trivial
    | cons _ _ ih => exact ⟨fun _ => rfl, ih⟩
  induction C generalizing j with
  | nil => trivial
  | cons x xs ih =>
    cases j with
    | zero => exact ⟨h, r xs⟩
    | succ j => exact ⟨fun _ => rfl, ih⟩

theorem set_set {α} (C : List α) (j : Nat) (a b : α) : (C.set j a).set j b = C.set j b := by simp

/-- The stack of a routine: segment `j`, with the stack pointer at offset `o`, a multiple of 4, and three words above it. -/
structure Frame (G : List Seg) (C : List Mm) (j : Nat) (g : Seg) (o : Nat) (sp : Word) : Prop where
  hG : G[j]? = some g
  hC : j < C.length
  hsp : sp = g.at o
  room : o + 12 ≤ g.2
  align : (g.1.toNat + o) % 4 = 0

section
variable {t : Word} {j o : Nat} {g : Seg} {c : Mm} {a7 a8 a9 a10 a11 a12 sp a14 a15 : Word}

/-- One instruction of `srun` is one of the machine. -/
theorem sstep_sound (hE : E.Ok img G) (F : Frame G C j g o sp) {i k s k' s'} (hi : instr img (t + k) = some (i, 2)) (hs : sstep i k s = some (k', s'))
    (h : WP E G (s'.regs a7 a8 a9 a10 a11 a12 sp a14 a15) (t + k') s'.f 0 (C.set j (s'.mem o c)) Q) :
    WP E G (s.regs a7 a8 a9 a10 a11 a12 sp a14 a15) (t + k) s.f 0 (C.set j (s.mem o c)) Q := by
  have e2 : t + k + 2 = t + (k + 2) := BitVec.add_assoc ..
  have hCj : ∀ m : Mm, (C.set j m)[j]? = some m := fun m => by simp [F.hC]
  refine WP.ex hE hi ?_
  unfold sstep at hs
  split at hs
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨a, ha, ⟨b, cc⟩, hb, u, hu, rfl, rfl⟩ := hs
    obtain ⟨h1, h2⟩ := Small.op_ok (pc := t + k) hb (a7 := a7) (a8 := a8) (a9 := a9) (a10 := a10) (a11 := a11) (a12 := a12) (sp := sp) (a14 := a14) (a15 := a15)
    obtain ⟨hr, _, e0, e1, e3⟩ := Small.set_regs hu (a7 := a7) (a8 := a8) (a9 := a9) (a10 := a10) (a11 := a11) (a12 := a12) (sp := sp) (a14 := a14) (a15 := a15)
    refine EX.alu ?_
    simp only [gt, ite_eq_right (Small.get_ne ha).2, Small.get_regs ha, h1, h2, spv, ite_eq_right (Small.set_ne hu).1, hr, e2]
    simp only [Small.mem, e0, e1, e3] at h ⊢
    exact h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨⟨b, cc⟩, hb, u, hu, rfl, rfl⟩ := hs
    obtain ⟨h1, h2⟩ := Small.op_ok (pc := t + k) hb (a7 := a7) (a8 := a8) (a9 := a9) (a10 := a10) (a11 := a11) (a12 := a12) (sp := sp) (a14 := a14) (a15 := a15)
    obtain ⟨hr, _, e0, e1, e3⟩ := Small.set_regs hu (a7 := a7) (a8 := a8) (a9 := a9) (a10 := a10) (a11 := a11) (a12 := a12) (sp := sp) (a14 := a14) (a15 := a15)
    refine EX.mov ?_
    simp only [h1, h2, spv, ite_eq_right (Small.set_ne hu).1, hr, e2]
    simp only [Small.mem, e0, e1, e3] at h ⊢
    exact h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨a, ha, ⟨b, cc⟩, hb, rfl, rfl⟩ := hs
    obtain ⟨h1, h2⟩ := Small.op_ok (pc := t + k) hb (a7 := a7) (a8 := a8) (a9 := a9) (a10 := a10) (a11 := a11) (a12 := a12) (sp := sp) (a14 := a14) (a15 := a15)
    refine EX.test ?_
    simp only [gt, ite_eq_right (Small.get_ne ha).2, Small.get_regs ha, h1, h2, e2]
    exact h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨a, ha, b, hb, u, hu, rfl, rfl⟩ := hs
    obtain ⟨hr, _, e0, e1, e3⟩ := Small.set_regs hu (a7 := a7) (a8 := a8) (a9 := a9) (a10 := a10) (a11 := a11) (a12 := a12) (sp := sp) (a14 := a14) (a15 := a15)
    refine EX.shift ?_
    simp only [Small.get_regs ha, Small.get_regs hb, hr, e2]
    simp only [Small.mem, e0, e1, e3] at h ⊢
    exact h
  · rename_i sg rt d
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨v, hv, u, hu, rfl, rfl⟩ := hs
    obtain ⟨hl, hd, ha⟩ := Small.slot_ok hv (o := o) (c := c)
    obtain ⟨hr, ef, e0, e1, e3⟩ := Small.set_regs hu (a7 := a7) (a8 := a8) (a9 := a9) (a10 := a10) (a11 := a11) (a12 := a12) (sp := sp) (a14 := a14) (a15 := a15)
    refine EX.ldr hE F.hG (hCj _) (off := o + d.toNat) ?_ (by have := F.room; simp only [Size.bytes]; omega)
      (.inr (.inr (by have := F.align; simp only [Size.bytes]; omega))) (Small.set_ne hu).2 ?_
    · show sp + d = _
      rw [F.hsp]; simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · have : ldv sg .w v = v := by cases sg <;> rfl
      simp only [hl, this, awb, spv, ite_eq_right (Small.set_ne hu).1, hr, e2]
      rw [← ef]
      simp only [Small.mem, e0, e1, e3] at h ⊢
      exact h
  · rename_i rt d
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨v, hv, u, hu, rfl, rfl⟩ := hs
    obtain ⟨hm, hd, ha, ef, er⟩ := Small.setSlot_ok hu (o := o) (c := c)
    refine EX.str hE F.hG (hCj _) (off := o + d.toNat) ?_ (by have := F.room; simp only [Size.bytes]; omega)
      (.inr (.inr (by have := F.align; simp only [Size.bytes]; omega))) ?_
    · show sp + d = _
      rw [F.hsp]; simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · simp only [Small.get_regs hv, awb, e2, set_set]
      rw [er, ef] at h
      exact h.same (same_set hm)
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    refine EX.b (fun hc => ?_) (fun hc => ?_)
    · simp only [hc, ↓reduceIte] at h; simpa only [BitVec.add_assoc] using h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; simpa only [BitVec.add_assoc] using h
  · cases hs

/-- What `srun` reaches, the machine reaches. -/
theorem To.sound (hE : E.Ok img G) (F : Frame G C j g o sp) {code k s k' s'} (hc : HasCode img t code) (hT : To code (k, s) (k', s'))
    (h : WP E G (s'.regs a7 a8 a9 a10 a11 a12 sp a14 a15) (t + k') s'.f 0 (C.set j (s'.mem o c)) Q) :
    WP E G (s.regs a7 a8 a9 a10 a11 a12 sp a14 a15) (t + k) s.f 0 (C.set j (s.mem o c)) Q := by
  obtain ⟨n, hn⟩ := hT
  induction n generalizing k s with
  | zero => simp only [srun, Option.some.injEq, Prod.mk.injEq] at hn; obtain ⟨rfl, rfl⟩ := hn; exact h
  | succ n ih =>
    simp only [srun] at hn
    by_cases he : k.toNat % 2 = 0
    · simp only [he, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hn
      obtain ⟨i, hi, ⟨k1, s1⟩, h1, h2⟩ := hn
      have hi' : code[k.toNat / 2]? = some (some i) := by
        cases hx : code[k.toNat / 2]? with
        | none => rw [hx] at hi; cases hi
        | some y => rw [hx] at hi; cases y with
          | none => cases hi
          | some z => cases hi; rfl
      have hk : t + BitVec.ofNat 32 (2 * (k.toNat / 2)) = t + k := by
        rw [show 2 * (k.toNat / 2) = k.toNat by omega, ofNat_toNat]
      exact sstep_sound hE F (hk ▸ hc _ _ hi') h1 (ih h2)
    · simp [he] at hn

/-- The three words of the frame are named: they are what the memory holds. -/
theorem slots_same {c : Mm} {o : Nat} (s : Small) (h0 : s.s0 = c.load .w o) (h1 : s.s1 = c.load .w (o + 4)) (h2 : s.s2 = c.load .w (o + 8)) (i : Nat) :
    c.get i = (s.mem o c).get i := by
  have key : ∀ (m : Mm) (p : Nat) (v : Word), v = c.load .w p → (∀ i, c.get i = m.get i) → ∀ i, c.get i = (Mm.wr p .w v m).get i := by
    intro m p v hv hm i
    simp only [Mm.get]
    split
    · rename_i hi
      subst hv
      rw [Mm.load_eq]
      simp only [Size.bytes] at hi
      have : i = p ∨ i = p + 1 ∨ i = p + 2 ∨ i = p + 3 := by omega
      simp only [rdf]
      rcases this with rfl | rfl | rfl | rfl
      all_goals
        simp only [Nat.sub_self, Nat.add_sub_cancel_left]
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
        have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · exact hm i
  exact key _ _ _ h2 (key _ _ _ h1 (key _ _ _ h0 fun _ => rfl)) i
end

end CortexM.Prove
