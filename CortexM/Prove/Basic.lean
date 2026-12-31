import CortexM.Machine.Entry
import CortexM.Machine.Lemmas
/-!
Symbolic states for proofs of whole functions.

Memory of a call is a list of segments: writable data of the image, the stack, the regions of the
contract. `Rep` ties a machine memory to one symbolic content `Mm` per segment, so stores to one
segment never have to be compared with another one. `WP E G r pc f it C Q` says that the run from
such a state reaches the return address in a state that meets `Q`.
-/
namespace CortexM.Prove
open CortexM.Machine CC2Lean

/-! ### Contents of a segment -/

/-- Contents by offset: the initial bytes and the stores since. -/
inductive Mm where
  | base (f : Nat → Byte)
  | wr (off : Nat) (sz : Size) (v : Word) (m : Mm)

def Mm.get : Mm → Nat → Byte
  | .base f, j => f j
  | .wr off sz v m, j => if off ≤ j ∧ j < off + sz.bytes then v.extractLsb' (8 * (j - off)) 8 else m.get j

/-- Little-endian read by offset. -/
def rdf (f : Nat → Byte) (sz : Size) (off : Nat) : Word :=
  match sz with
  | .b => (f off).setWidth 32
  | .h => (f (off + 1) ++ f off).setWidth 32
  | .w => f (off + 3) ++ f (off + 2) ++ f (off + 1) ++ f off

/-- Read at a known offset. The kernel evaluates it. -/
def Mm.load (sz : Size) (off : Nat) : Mm → Word
  | .base f => rdf f sz off
  | .wr o s v m =>
    bif Nat.beq o off && Nat.beq s.bytes sz.bytes then sz.trunc v
    else bif Nat.ble (o + s.bytes) off || Nat.ble (off + sz.bytes) o then m.load sz off
    else rdf (Mm.wr o s v m).get sz off

theorem rdf_congr {f g : Nat → Byte} {sz : Size} {off : Nat}
    (h : ∀ j < sz.bytes, f (off + j) = g (off + j)) : rdf f sz off = rdf g sz off := by
  have h0 := h 0
  cases sz
  · simp only [rdf, Nat.add_zero, Size.bytes] at *; rw [h0 (by omega)]
  · have h1 := h 1; simp only [rdf, Nat.add_zero, Size.bytes] at *; rw [h0 (by omega), h1 (by omega)]
  · have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [rdf, Nat.add_zero, Size.bytes] at *
    rw [h0 (by omega), h1 (by omega), h2 (by omega), h3 (by omega)]

private theorem bytes_inj {s t : Size} (h : s.bytes = t.bytes) : s = t := by
  cases s <;> cases t <;> simp_all

theorem rdf_wr_same (off : Nat) (sz : Size) (v : Word) (m : Mm) :
    rdf (Mm.wr off sz v m).get sz off = sz.trunc v := by
  have key := read_write_same (fun _ => 0) sz 0#32 v
  have e : ∀ k < sz.bytes, (Mm.wr off sz v m).get (off + k) = Mem.write (fun _ => 0) sz 0#32 v (BitVec.ofNat 32 k) := by
    intro k hk
    have : k < 4 := by cases sz <;> simp at hk <;> omega
    have e : (BitVec.ofNat 32 k - 0#32).toNat = k := by simp; omega
    simp only [Mm.get, Mem.write]
    rw [e, ite_eq_left (by omega), ite_eq_left hk, Nat.add_sub_cancel_left]
  rw [← key]
  have h0 : 0 < sz.bytes → _ := e 0
  cases sz
  · simp only [Size.bytes, Nat.add_zero] at h0
    simp only [rdf, Mem.read]; rw [h0 (by omega)]
  · have h1 := e 1
    simp only [Size.bytes, Nat.add_zero] at h0 h1
    simp only [rdf, Mem.read]; rw [h0 (by omega), h1 (by omega)]; rfl
  · have h1 := e 1; have h2 := e 2; have h3 := e 3
    simp only [Size.bytes, Nat.add_zero] at h0 h1 h2 h3
    simp only [rdf, Mem.read]; rw [h0 (by omega), h1 (by omega), h2 (by omega), h3 (by omega)]; rfl

theorem rdf_wr_ne {o off : Nat} {s sz : Size} {v : Word} {m : Mm}
    (h : o + s.bytes ≤ off ∨ off + sz.bytes ≤ o) :
    rdf (Mm.wr o s v m).get sz off = rdf m.get sz off := by
  apply rdf_congr; intro j hj; simp only [Mm.get]; rw [ite_eq_right (by omega)]

theorem Mm.load_eq (m : Mm) (sz : Size) (off : Nat) : m.load sz off = rdf m.get sz off := by
  induction m with
  | base f => rfl
  | wr o s v m ih =>
    simp only [Mm.load]
    cases h : (Nat.beq o off && Nat.beq s.bytes sz.bytes)
    · cases h' : (Nat.ble (o + s.bytes) off || Nat.ble (off + sz.bytes) o)
      · rfl
      · simp only [Bool.cond_true, Bool.cond_false]; rw [ih, rdf_wr_ne]
        simpa [Nat.ble_eq] using h'
    · simp only [Bool.cond_true]
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨rfl, h2⟩ := h; cases bytes_inj h2; rw [rdf_wr_same]

/-! ### Segments and memory -/

/-- Address and size. -/
abbrev Seg := Word × Nat

def Seg.at (g : Seg) (j : Nat) : Word := g.1 + BitVec.ofNat 32 j

/-- What stays fixed during a call: configuration, return address, the state at entry. -/
structure Env where
  cfg : Config
  stop : Word
  σ : State
  m0 : Mem

/-- `m` holds the contents `C` in the segments and is as at entry elsewhere. -/
structure Rep (E : Env) (G : List Seg) (C : List Mm) (m : Mem) : Prop where
  len : C.length = G.length
  seg : ∀ k (h : k < G.length), ∀ j < G[k].2, m (G[k].at j) = (C[k]'(by omega)).get j
  rest : ∀ a : Word, (∀ g ∈ G, ¬ Range.has (g.1.toNat, g.2) a.toNat) → m a = E.m0 a

def codeHas (img : Image) (a : Word) (n : Nat) : Bool :=
  img.code.any fun c => Region.covers ⟨c.base, c.size, .rom⟩ a n

structure Env.Ok (E : Env) (img : Image) (G : List Seg) : Prop where
  prof : E.cfg.profile = img.profile
  rom : E.cfg.rom = img.rom
  noTrap : E.cfg.unalignTrap = false
  noDiv : E.cfg.divTrap = false
  code : ∀ a n, 0 < n → codeHas img a n = true → E.cfg.kindAt a n = some .rom
  ram : ∀ k (h : k < G.length), ∀ off n, 0 < n → off + n ≤ G[k].2 →
    E.cfg.kindAt (G[k].at off) n = some (.ram false)
  bound : ∀ g ∈ G, g.1.toNat + g.2 < 2 ^ 32
  apart : ∀ j k (hj : j < G.length) (hk : k < G.length), j ≠ k → ∀ x < G[j].2, ∀ y < G[k].2,
    G[j].1.toNat + x ≠ G[k].1.toNat + y
  even : E.stop.toNat % 2 = 0
  stop : ∀ a n, 0 < n → codeHas img a n = true → a ≠ E.stop
  thread : E.σ.sys.ipsr = 0

theorem Seg.at_toNat {g : Seg} {j : Nat} (h : g.1.toNat + g.2 < 2 ^ 32) (hj : j < g.2) :
    (g.at j).toNat = g.1.toNat + j := add_ofNat_toNat h hj

theorem read_rep {E : Env} {G} {C : List Mm} {m : Mem} (hm : Rep E G C m) {k : Nat} (hk : k < G.length)
    {sz : Size} {off : Nat} (h : off + sz.bytes ≤ G[k].2) :
    m.read sz (G[k].at off) = rdf (C[k]'(by rw [hm.len]; exact hk)).get sz off := by
  have e : ∀ j < sz.bytes, m (G[k].at off + BitVec.ofNat 32 j) = (C[k]'(by rw [hm.len]; exact hk)).get (off + j) := by
    intro j hj
    rw [← hm.seg k hk (off + j) (by omega)]; congr 1
    simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc]
  have h0 := e 0
  cases sz
  · simp only [rdf, Mem.read, Size.bytes, BitVec.add_zero, Nat.add_zero] at *; rw [h0 (by omega)]
  · have h1 := e 1
    simp only [rdf, Mem.read, Size.bytes, BitVec.add_zero, Nat.add_zero] at *
    rw [h0 (by omega)]; erw [h1 (by omega)]
  · have h1 := e 1; have h2 := e 2; have h3 := e 3
    simp only [rdf, Mem.read, Size.bytes, BitVec.add_zero, Nat.add_zero] at *
    rw [h0 (by omega)]; erw [h1 (by omega), h2 (by omega), h3 (by omega)]

theorem write_rep {E : Env} {img G} (hE : E.Ok img G) {C : List Mm} {m : Mem} (hm : Rep E G C m) {k : Nat} (hk : k < G.length)
    {sz : Size} {off : Nat} (h : off + sz.bytes ≤ G[k].2) (v : Word) :
    Rep E G (C.set k (.wr off sz v (C[k]'(by rw [hm.len]; exact hk)))) (m.write sz (G[k].at off) v) := by
  have hb := hE.bound _ (List.getElem_mem hk)
  have h4 : 0 < sz.bytes := by cases sz <;> decide
  have ea := Seg.at_toNat (j := off) hb (by omega)
  have hsub : ∀ x : Word, (x - G[k].at off).toNat < sz.bytes ↔
      G[k].1.toNat + off ≤ x.toNat ∧ x.toNat < G[k].1.toNat + off + sz.bytes := by
    intro x; rw [sub_lt_iff (by omega), ea]
  refine ⟨by simp [hm.len], ?_, ?_⟩
  · intro k' hk' j hj
    have hb' := hE.bound _ (List.getElem_mem hk')
    have ej := Seg.at_toNat hb' hj
    simp only [Mem.write]
    rw [List.getElem_set]
    by_cases e : k = k'
    · subst e
      simp only [↓reduceIte, Mm.get]
      by_cases hin : off ≤ j ∧ j < off + sz.bytes
      · rw [ite_eq_left ((hsub _).2 (by omega)), ite_eq_left hin]
        congr 2; rw [BitVec.toNat_sub, ej, ea]; have := G[k].1.isLt; omega
      · rw [ite_eq_right (fun h' => hin (by have := (hsub _).1 h'; omega)), ite_eq_right hin]
        exact hm.seg k hk j hj
    · rw [ite_eq_right e]
      rw [ite_eq_right]
      · exact hm.seg k' hk' j hj
      · intro h'
        have := (hsub _).1 h'
        have := hE.apart k k' hk hk' e (j + G[k'].1.toNat - G[k].1.toNat) (by omega) j hj
        omega
  · intro a ha
    have := ha _ (List.getElem_mem hk)
    simp only [Range.has] at this
    simp only [Mem.write]
    rw [ite_eq_right]
    · exact hm.rest a ha
    · intro h'; have := (hsub _).1 h'; omega

/-! ### Registers and states -/

def regs (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Word) : Reg → Word := fun k =>
  match k with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8
  | 9 => a9 | 10 => a10 | 11 => a11 | 12 => a12 | 13 => a13 | 14 => a14 | _ => a15

theorem reg_cases : ∀ k : Reg, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by
  decide

theorem regs_eta (r : Reg → Word) : r = regs (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9)
    (r 10) (r 11) (r 12) (r 13) (r 14) (r 15) := by
  funext k
  rcases reg_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

section
variable (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 v : Word)
local macro "updreg" : tactic => `(tactic| (funext k; rcases reg_cases k with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl))
theorem upd0 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 0 v = regs v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 := by updreg
theorem upd1 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 1 v = regs a0 v a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 := by updreg
theorem upd2 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 2 v = regs a0 a1 v a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 := by updreg
theorem upd3 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 3 v = regs a0 a1 a2 v a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 := by updreg
theorem upd4 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 4 v = regs a0 a1 a2 a3 v a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 := by updreg
theorem upd5 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 5 v = regs a0 a1 a2 a3 a4 v a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 := by updreg
theorem upd6 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 6 v = regs a0 a1 a2 a3 a4 a5 v a7 a8 a9 a10 a11 a12 a13 a14 a15 := by updreg
theorem upd7 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 7 v = regs a0 a1 a2 a3 a4 a5 a6 v a8 a9 a10 a11 a12 a13 a14 a15 := by updreg
theorem upd8 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 8 v = regs a0 a1 a2 a3 a4 a5 a6 a7 v a9 a10 a11 a12 a13 a14 a15 := by updreg
theorem upd9 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 9 v = regs a0 a1 a2 a3 a4 a5 a6 a7 a8 v a10 a11 a12 a13 a14 a15 := by updreg
theorem upd10 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 10 v = regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v a11 a12 a13 a14 a15 := by updreg
theorem upd11 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 11 v = regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v a12 a13 a14 a15 := by updreg
theorem upd12 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 12 v = regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v a13 a14 a15 := by updreg
theorem upd13 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 13 v = regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 v a14 a15 := by updreg
theorem upd14 : upd (regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) 14 v = regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 v a15 := by updreg
end

/-- The machine state with these registers, PC, flags, ITSTATE and memory, and the rest as in `σ`. -/
def St (σ : State) (r : Reg → Word) (pc : Word) (f : Flags) (it : BitVec 8) (m : Mem) : State :=
  { σ with r := r, pc := pc, f := f, it := it, mem := m }

/-- `E` with this state of the local exclusive monitor: address and size of the open LDREX, if there is one. -/
def Env.mon (E : Env) (x : Option (Word × Size)) : Env := { E with σ := { E.σ with excl := x } }

/-- From this state the run reaches the return address with registers and memory that meet `Q`. The exclusive monitor
may be left in any state. -/
def WP (E : Env) (G : List Seg) (r : Reg → Word) (pc : Word) (f : Flags) (it : BitVec 8) (C : List Mm)
    (Q : (Reg → Word) → List Mm → Prop) : Prop :=
  ∀ m, Rep E G C m → ∃ n r' f' m' C' x, run E.cfg E.stop n (St E.σ r pc f it m) = .done (St (E.mon x).σ r' E.stop f' 0 m') ∧
    Rep E G C' m' ∧ Q r' C'

theorem WP.done {E G r f C Q} (h : Q r C) : WP E G r E.stop f 0 C Q :=
  fun m hm => ⟨0, r, f, m, C, E.σ.excl, run_stop _ _ _ rfl, hm, h⟩

/-- The instruction at an address of the image. Computed by the kernel. -/
def instr (img : Image) (a : Word) : Option (Instr × Word) :=
  if a.getLsbD 0 || !codeHas img a 2 then none else
  let w1 := img.rom (a + 1) ++ img.rom a
  if isWide w1 then
    if !codeHas img (a + 2) 2 then none else
    (decode img.profile w1 (img.rom (a + 2 + 1) ++ img.rom (a + 2))).map (·, 4)
  else (decode img.profile w1 0).map (·, 2)

theorem instr_at {E : Env} {img G} (hE : E.Ok img G) {a : Word} {x} (h : instr img a = some x) :
    instrAt E.cfg a = some x ∧ a ≠ E.stop := by
  unfold instr at h; unfold instrAt
  cases h1 : a.getLsbD 0 <;> cases h2 : codeHas img a 2 <;>
    simp only [h1, h2, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true, ↓reduceIte, reduceCtorEq,
      Bool.false_eq_true] at h
  have k1 := hE.code a 2 (by omega) h2
  refine ⟨?_, hE.stop a 2 (by omega) h2⟩
  rw [k1, hE.rom, hE.prof]
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases hw : isWide (img.rom (a + 1) ++ img.rom a) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact h
  · cases h3 : codeHas img (a + 2) 2 <;>
      simp only [h3, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
    rw [hE.code _ 2 (by omega) h3]; simpa using h

/-- One instruction. All rules for single instructions are instances. -/
theorem WP.step {E : Env} {img G} (hE : E.Ok img G) {r pc f it C Q i len}
    (hi : instr img pc = some (i, len))
    (h : ∀ m, Rep E G C m → ∃ r' pc' f' it' C' m', issue E.cfg i len (St E.σ r pc f it m) = .next (St E.σ r' pc' f' it' m') ∧
      Rep E G C' m' ∧ WP E G r' pc' f' it' C' Q) :
    WP E G r pc f it C Q := by
  intro m hm
  obtain ⟨r', pc', f', it', C', m', hs, hm', hw⟩ := h m hm
  obtain ⟨n, r'', f'', m'', C'', x, hr, hR, hQ⟩ := hw m' hm'
  obtain ⟨h1, h2⟩ := instr_at hE hi
  exact ⟨n + 1, r'', f'', m'', C'', x, by rw [run_step h2 ((step_eq_issue (s := St E.σ r pc f it m) h1).trans hs)]; exact hr, hR, hQ⟩

theorem Env.Ok.mon {E : Env} {img G} (h : E.Ok img G) (x) : (E.mon x).Ok img G :=
  ⟨h.prof, h.rom, h.noTrap, h.noDiv, h.code, h.ram, h.bound, h.apart, h.even, h.stop, h.thread⟩
theorem rep_mon {E : Env} {G C m} {x} (h : Rep E G C m) : Rep (E.mon x) G C m := ⟨h.len, h.seg, h.rest⟩
theorem mon_rep {E : Env} {G C m} {x} (h : Rep (E.mon x) G C m) : Rep E G C m := ⟨h.len, h.seg, h.rest⟩

/-- One instruction that changes the exclusive monitor. -/
theorem WP.stepMon {E : Env} {img G} (hE : E.Ok img G) {r pc f it C Q i len}
    (hi : instr img pc = some (i, len))
    (h : ∀ m, Rep E G C m → ∃ x r' pc' f' it' C' m', issue E.cfg i len (St E.σ r pc f it m) = .next (St (E.mon x).σ r' pc' f' it' m') ∧
      Rep E G C' m' ∧ WP (E.mon x) G r' pc' f' it' C' Q) :
    WP E G r pc f it C Q := by
  intro m hm
  obtain ⟨x, r', pc', f', it', C', m', hs, hm', hw⟩ := h m hm
  obtain ⟨n, r'', f'', m'', C'', y, hr, hR, hQ⟩ := hw m' (rep_mon hm')
  obtain ⟨h1, h2⟩ := instr_at hE hi
  exact ⟨n + 1, r'', f'', m'', C'', y, by rw [run_step h2 ((step_eq_issue (s := St E.σ r pc f it m) h1).trans hs)]; exact hr, mon_rep hR, hQ⟩

end CortexM.Prove
