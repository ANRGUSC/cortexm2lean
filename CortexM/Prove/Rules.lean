import CortexM.Prove.Basic
/-!
One rule per instruction form. A rule takes the state before the instruction and leaves the goal for
the state after it. Values are functions of registers, never of the whole machine state.
-/
namespace CortexM.Prove
open CortexM.Machine

variable {E : Env} {img : Image} {G : List Seg} {r : Reg → Word} {pc : Word} {f : Flags} {it : BitVec 8}
  {C : List Mm} {Q : (Reg → Word) → List Mm → Prop} {len : Word}

/-- Register operand, 15 is the instruction address plus 4. -/
def gt (r : Reg → Word) (pc : Word) (i : Reg) : Word := if i = 15 then pc + 4 else r i

def oval (o : Opnd) (r : Reg → Word) (pc : Word) (c : Bool) : Word :=
  match o with
  | .imm v _ => v
  | .r rm => gt r pc rm
  | .sh rm t n => t.val (gt r pc rm) n c

def ocar (o : Opnd) (r : Reg → Word) (pc : Word) (c : Bool) : Bool :=
  match o with
  | .imm _ (some b) => b
  | .imm _ none => c
  | .r _ => c
  | .sh rm t n => t.carry (gt r pc rm) n c

/-- SP keeps bits 1:0 clear. -/
def spv (i : Reg) (v : Word) : Word := if i = 13 then v &&& 0xFFFFFFFC#32 else v

/-- `exec` of an instruction whose condition holds. -/
def EX (E : Env) (G : List Seg) (i : Instr) (len : Word) (r : Reg → Word) (pc : Word) (f : Flags) (it : BitVec 8)
    (C : List Mm) (Q : (Reg → Word) → List Mm → Prop) : Prop :=
  ∀ m, Rep E G C m → ∃ r' pc' f' it' C' m', exec E.cfg i len (St E.σ r pc f it m) = .next (St E.σ r' pc' f' it' m') ∧
    Rep E G C' m' ∧ WP E G r' pc' f' it' C' Q

theorem WP.ex (hE : E.Ok img G) {i} (hi : instr img pc = some (i, len)) (h : EX E G i len r pc f 0 C Q) :
    WP E G r pc f 0 C Q :=
  WP.step hE hi fun m hm => by
    obtain ⟨r', pc', f', it', C', m', h1, h2⟩ := h m hm
    exact ⟨r', pc', f', it', C', m', by rw [← h1]; simp [issue, St], h2⟩

/-- Flags are kept by 16-bit data processing in an IT block. -/
def itInstr (i : Instr) (len : Word) : Instr := if len == 2 then i.noFlags else i

theorem WP.itx (hE : E.Ok img G) {i} (hi : instr img pc = some (i, len)) {c : Cond} {it' : BitVec 8}
    (h0 : it ≠ 0) (hok : i.itOk (len == 2) (it &&& 15 == 8) = true) (hb : i.isBkpt = false)
    (hc : condOf (it >>> 4).toNat = c) (ha : itAdvance it = it')
    (h1 : c.holds f = true → EX E G (itInstr i len) len r pc f it' C Q)
    (h2 : c.holds f = false → WP E G r (pc + len) f it' C Q) : WP E G r pc f it C Q :=
  WP.step hE hi fun m hm => by
    subst hc ha
    cases h : (condOf (it >>> 4).toNat).holds f
    · refine ⟨r, pc + len, f, _, C, m, ?_, hm, h2 h⟩
      simp only [issue, St, ite_eq_right h0, execIt, hok, hb, h]; rfl
    · obtain ⟨r', pc', f', it', C', m', h3, h4⟩ := h1 h m hm
      refine ⟨r', pc', f', it', C', m', ?_, h4⟩
      rw [← h3]
      simp only [issue, St, ite_eq_right h0, execIt, hok, hb, h, itInstr]; rfl

/-- A register instruction in an IT block, as a conditional value. -/
theorem WP.itv (hE : E.Ok img G) {i} (hi : instr img pc = some (i, len)) {c : Cond} {it' : BitVec 8}
    (h0 : it ≠ 0) (hok : i.itOk (len == 2) (it &&& 15 == 8) = true) (hb : i.isBkpt = false)
    (hc : condOf (it >>> 4).toNat = c) (ha : itAdvance it = it') {rd : Reg} {v : Word} {f' : Flags}
    (hx : ∀ Q, WP E G (upd r rd v) (pc + len) f' it' C Q → EX E G (itInstr i len) len r pc f it' C Q)
    (h : WP E G (upd r rd (if c.holds f = true then v else r rd)) (pc + len) (if c.holds f = true then f' else f) it' C Q) :
    WP E G r pc f it C Q := by
  refine WP.itx hE hi h0 hok hb hc ha (fun hh => hx Q ?_) (fun hh => ?_)
  · simpa [hh] using h
  · have e : upd r rd (r rd) = r := by funext k; simp only [upd]; split <;> simp_all
    simpa [hh, e] using h

/-! ### No memory access -/

private theorem mk {i r' pc' f' it'} (hx : ∀ m, exec E.cfg i len (St E.σ r pc f it m) = .next (St E.σ r' pc' f' it' m))
    (h : WP E G r' pc' f' it' C Q) : EX E G i len r pc f it C Q :=
  fun m hm => ⟨r', pc', f', it', C, m, hx m, hm, h⟩

theorem EX.nop (h : WP E G r (pc + len) f it C Q) : EX E G .nop len r pc f it C Q := mk (fun _ => rfl) h

theorem EX.itt {st} (h : WP E G r (pc + len) f st C Q) : EX E G (.it st) len r pc f it C Q := mk (fun _ => rfl) h

theorem opnd_val (o : Opnd) {m} : o.val (St E.σ r pc f it m) = oval o r pc f.c := by cases o <;> rfl
theorem opnd_carry (o : Opnd) {m} : o.carry (St E.σ r pc f it m) = ocar o r pc f.c := by
  rcases o with ⟨v, _ | _⟩ | _ | _ <;> rfl

theorem EX.alu {op sf rd rn o}
    (h : WP E G (upd r rd (spv rd (op.val (gt r pc rn) (oval o r pc f.c) f.c))) (pc + len)
      (if sf then op.flags f (gt r pc rn) (oval o r pc f.c) (ocar o r pc f.c) else f) it C Q) :
    EX E G (.alu op sf rd rn o) len r pc f it C Q :=
  mk (fun m => by simp only [exec, opnd_val, opnd_carry]; rfl) h

theorem EX.mov {sf rd o}
    (h : WP E G (upd r rd (spv rd (oval o r pc f.c))) (pc + len)
      (if sf then logicFlags f (ocar o r pc f.c) (oval o r pc f.c) else f) it C Q) :
    EX E G (.mov sf rd o) len r pc f it C Q :=
  mk (fun m => by simp only [exec, opnd_val, opnd_carry]; rfl) h

theorem EX.mvn {sf rd o}
    (h : WP E G (upd r rd (spv rd (~~~ oval o r pc f.c))) (pc + len)
      (if sf then logicFlags f (ocar o r pc f.c) (~~~ oval o r pc f.c) else f) it C Q) :
    EX E G (.mvn sf rd o) len r pc f it C Q :=
  mk (fun m => by simp only [exec, opnd_val, opnd_carry]; rfl) h

theorem EX.test {op rn o}
    (h : WP E G r (pc + len) (op.flags f (gt r pc rn) (oval o r pc f.c) (ocar o r pc f.c)) it C Q) :
    EX E G (.test op rn o) len r pc f it C Q :=
  mk (fun m => by simp only [exec, opnd_val, opnd_carry]; rfl) h

theorem EX.addSp {d} (h : WP E G (upd r 13 (r 13 + d)) (pc + len) f it C Q) : EX E G (.addSp d) len r pc f it C Q :=
  mk (fun _ => rfl) h
theorem EX.adr {rd d} (h : WP E G (upd r rd (((pc + 4) &&& 0xFFFFFFFC#32) + d)) (pc + len) f it C Q) :
    EX E G (.adr rd d) len r pc f it C Q := mk (fun _ => rfl) h
theorem EX.movt {rd} {v : Word} (h : WP E G (upd r rd ((r rd &&& 0xFFFF#32) ||| (v <<< 16))) (pc + len) f it C Q) :
    EX E G (.movt rd v) len r pc f it C Q := mk (fun _ => by simp only [exec]; rfl) h

theorem EX.shift {t sf rd rn rm}
    (h : WP E G (upd r rd (t.val (r rn) ((r rm).toNat % 256) f.c)) (pc + len)
      (if sf then logicFlags f (t.carry (r rn) ((r rm).toNat % 256) f.c) (t.val (r rn) ((r rm).toNat % 256) f.c) else f) it C Q) :
    EX E G (.shift t sf rd rn rm) len r pc f it C Q := mk (fun _ => rfl) h

theorem EX.un {op rd rm} (h : WP E G (upd r rd (op.val (r rm))) (pc + len) f it C Q) :
    EX E G (.un op rd rm) len r pc f it C Q := mk (fun _ => rfl) h
theorem EX.ext {sg sz rd rm rot}
    (h : WP E G (upd r rd (if sg then sz.sext ((r rm).rotateRight rot) else sz.trunc ((r rm).rotateRight rot))) (pc + len) f it C Q) :
    EX E G (.ext sg sz rd rm rot) len r pc f it C Q := mk (fun _ => rfl) h
theorem EX.mul {sf rd rn rm}
    (h : WP E G (upd r rd (r rn * r rm)) (pc + len) (if sf then logicFlags f f.c (r rn * r rm) else f) it C Q) :
    EX E G (.mul sf rd rn rm) len r pc f it C Q := mk (fun _ => rfl) h
theorem EX.mla {sub rd rn rm ra}
    (h : WP E G (upd r rd (if sub then r ra - r rn * r rm else r ra + r rn * r rm)) (pc + len) f it C Q) :
    EX E G (.mla sub rd rn rm ra) len r pc f it C Q := mk (fun _ => rfl) h

/-- Product of UMULL, SMULL, UMLAL, SMLAL. -/
def mullv (sg acc : Bool) (a b lo hi : Word) : BitVec 64 :=
  let p := if sg then a.signExtend 64 * b.signExtend 64 else a.setWidth 64 * b.setWidth 64
  if acc then p + (hi ++ lo) else p

theorem EX.mull {sg acc lo hi rn rm}
    (h : WP E G (upd (upd r lo ((mullv sg acc (r rn) (r rm) (r lo) (r hi)).extractLsb' 0 32)) hi
      ((mullv sg acc (r rn) (r rm) (r lo) (r hi)).extractLsb' 32 32)) (pc + len) f it C Q) :
    EX E G (.mull sg acc lo hi rn rm) len r pc f it C Q := mk (fun _ => rfl) h

theorem EX.div (hE : E.Ok img G) {sg rd rn rm}
    (h : WP E G (upd r rd (if sg then (r rn).sdiv (r rm) else r rn / r rm)) (pc + len) f it C Q) :
    EX E G (.div sg rd rn rm) len r pc f it C Q :=
  mk (fun _ => by simp only [exec, hE.noDiv, Bool.false_eq_true, false_and, ↓reduceIte]; rfl) h

theorem EX.bfx {sg rd rn lsb w} (h : WP E G (upd r rd (bfxVal sg (r rn) lsb w)) (pc + len) f it C Q) :
    EX E G (.bfx sg rd rn lsb w) len r pc f it C Q := mk (fun _ => rfl) h
theorem EX.bfi {rd rn lsb w}
    (h : WP E G (upd r rd ((r rd &&& ~~~fieldMask lsb w) ||| ((r rn <<< lsb) &&& fieldMask lsb w))) (pc + len) f it C Q) :
    EX E G (.bfi rd rn lsb w) len r pc f it C Q := mk (fun _ => rfl) h
theorem EX.bfc {rd lsb w} (h : WP E G (upd r rd (r rd &&& ~~~fieldMask lsb w)) (pc + len) f it C Q) :
    EX E G (.bfc rd lsb w) len r pc f it C Q := mk (fun _ => rfl) h

/-! ### Branches -/

theorem EX.b {c d} (h1 : c.holds f = true → WP E G r (pc + 4 + d) f it C Q)
    (h2 : c.holds f = false → WP E G r (pc + len) f it C Q) : EX E G (.b c d) len r pc f it C Q := by
  cases h : c.holds f
  · exact mk (r' := r) (pc' := pc + len) (f' := f) (it' := it) (fun m => by simp only [exec, St, h]; rfl) (h2 h)
  · exact mk (r' := r) (pc' := pc + 4 + d) (f' := f) (it' := it) (fun m => by simp only [exec, St, h]; rfl) (h1 h)

theorem EX.cbz {nz rn d} (h1 : ((r rn == 0) != nz) = true → WP E G r (pc + 4 + d) f it C Q)
    (h2 : ((r rn == 0) != nz) = false → WP E G r (pc + len) f it C Q) : EX E G (.cbz nz rn d) len r pc f it C Q := by
  cases h : ((r rn == 0) != nz)
  · exact mk (r' := r) (pc' := pc + len) (f' := f) (it' := it) (fun m => by simp only [exec, St, h]; rfl) (h2 h)
  · exact mk (r' := r) (pc' := pc + 4 + d) (f' := f) (it' := it) (fun m => by simp only [exec, St, h]; rfl) (h1 h)

theorem EX.bl {d} (h : WP E G (upd r 14 ((pc + 4) ||| 1)) (pc + 4 + d) f it C Q) : EX E G (.bl d) len r pc f it C Q :=
  mk (fun _ => rfl) h

theorem bxTo_eq (hE : E.Ok img G) {v t : Word} {m} (hv : v.getLsbD 0 = true) (ht : v &&& 0xFFFFFFFE#32 = t) :
    bxTo E.cfg v (St E.σ r pc f it m) = .next (St E.σ r t f it m) := by
  have : (St E.σ r pc f it m).sys.ipsr = 0 := hE.thread
  simp only [bxTo, this, hv, ne_eq, not_true_eq_false, false_and, ↓reduceIte, ht]; rfl

theorem EX.bx (hE : E.Ok img G) {rm v t} (he : gt r pc rm = v) (hv : v.getLsbD 0 = true) (ht : v &&& 0xFFFFFFFE#32 = t)
    (h : WP E G r t f it C Q) : EX E G (.bx rm) len r pc f it C Q :=
  mk (fun _ => (bxTo_eq hE (by subst he; exact hv) (by subst he; exact ht))) h

theorem EX.blx {rm v t} (he : r rm = v) (hv : v.getLsbD 0 = true) (ht : v &&& 0xFFFFFFFE#32 = t)
    (h : WP E G (upd r 14 ((pc + 2) ||| 1)) t f it C Q) : EX E G (.blx rm) len r pc f it C Q :=
  mk (fun m => by subst he ht; simp only [exec, St, hv]; rfl) h

theorem EX.movPc {rm t} (ht : gt r pc rm &&& 0xFFFFFFFE#32 = t) (h : WP E G r t f it C Q) : EX E G (.movPc rm) len r pc f it C Q :=
  mk (fun _ => by subst ht; rfl) h
theorem EX.addPc {rn rm t} (ht : (gt r pc rn + gt r pc rm) &&& 0xFFFFFFFE#32 = t) (h : WP E G r t f it C Q) :
    EX E G (.addPc rn rm) len r pc f it C Q :=
  mk (fun _ => by subst ht; rfl) h

/-- The caller's return address with the Thumb bit. -/
theorem stop_odd (hE : E.Ok img G) : (E.stop + 1).getLsbD 0 = true := by
  have := hE.even; have := E.stop.isLt
  simp only [BitVec.getLsbD, BitVec.toNat_add, Nat.testBit_zero, decide_eq_true_eq]
  show (E.stop.toNat + 1) % 2 ^ 32 % 2 = 1; omega
theorem stop_even (hE : E.Ok img G) : (E.stop + 1) &&& 0xFFFFFFFE#32 = E.stop := by
  have h := hE.even
  have h0 : E.stop.getLsbD 0 = false := by simp [BitVec.getLsbD, Nat.testBit_zero]; omega
  have e : E.stop + 1 = E.stop ||| 1#32 := by
    apply (BitVec.add_eq_or_of_and_eq_zero _ _ _)
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rcases i with _ | i
    · simp; simpa using h0
    · simp [BitVec.getLsbD_one]
  rw [e]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have k : ∀ i < 32, (0xFFFFFFFE#32).getLsbD i = !decide (i = 0) := by decide
  rw [BitVec.getLsbD_and, k i hi, BitVec.getLsbD_or]
  rcases i with _ | i
  · simp; simpa using h0
  · simp [BitVec.getLsbD_one]

/-! ### Memory -/

def ael (a : Addr) (r : Reg → Word) (pc : Word) : Word :=
  match a with
  | .off rn d => gt r pc rn + d
  | .pre rn d => gt r pc rn + d
  | .post rn _ => gt r pc rn
  | .idx rn rm n => gt r pc rn + (gt r pc rm <<< n)
  | .lit d => ((pc + 4) &&& 0xFFFFFFFC#32) + d

/-- `r'` after the write-back of the base, which is computed from `r`. -/
def awb (a : Addr) (r r' : Reg → Word) : Reg → Word :=
  match a with
  | .pre rn d => upd r' rn (spv rn (r rn + d))
  | .post rn d => upd r' rn (spv rn (r rn + d))
  | _ => r'

theorem addr_ea (a : Addr) {m} : a.ea (St E.σ r pc f it m) = ael a r pc := by cases a <;> rfl
theorem addr_wb (a : Addr) {m m' r'} : a.wb (St E.σ r pc f it m) (St E.σ r' pc f it m') = St E.σ (awb a r r') pc f it m' := by
  cases a <;> rfl

/-- Natural alignment where the profile asks for it. -/
def alignOk (p : Profile) (sz : Size) (b : Word) (off : Nat) : Prop :=
  sz = .b ∨ p = .v7m ∨ (b.toNat + off) % sz.bytes = 0

theorem not_strict (hE : E.Ok img G) {sz : Size} {g : Seg} {off : Nat} (hb : g.1.toNat + g.2 < 2 ^ 32) (ho : off < g.2)
    (ha : alignOk img.profile sz g.1 off) : E.cfg.strict = true → (g.at off).toNat % sz.bytes = 0 := by
  intro h
  rw [Seg.at_toNat hb ho]
  rcases ha with rfl | ha | ha
  · simp [Nat.mod_one]
  · simp [Config.strict, hE.prof, ha, hE.noTrap] at h
  · exact ha

theorem load_seg (hE : E.Ok img G) {m} (hm : Rep E G C m) {k off : Nat} {g : Seg} {c : Mm} {sz : Size} {st : Bool}
    (hG : G[k]? = some g) (hC : C[k]? = some c) (hn : off + sz.bytes ≤ g.2)
    (ha : st = true → (g.at off).toNat % sz.bytes = 0) :
    (St E.σ r pc f it m).load E.cfg st sz (g.at off) = .ok (c.load sz off, St E.σ r pc f it m) := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hG
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hC
  rw [load_ram (hE.ram k hk off sz.bytes (by cases sz <;> decide) hn) ha, Mm.load_eq, ← read_rep hm hk hn]; rfl

theorem load_code (hE : E.Ok img G) {m a} {sz : Size} {st : Bool} (hk : codeHas img a sz.bytes = true)
    (ha : st = true → a.toNat % sz.bytes = 0) :
    (St E.σ r pc f it m).load E.cfg st sz a = .ok (img.rom.read sz a, St E.σ r pc f it m) := by
  rw [load_rom (hE.code a sz.bytes (by cases sz <;> decide) hk) ha, hE.rom]

theorem store_seg (hE : E.Ok img G) {m} (hm : Rep E G C m) {k off : Nat} {g : Seg} {c : Mm} {sz : Size} {st : Bool} (v : Word)
    (hG : G[k]? = some g) (hC : C[k]? = some c) (hn : off + sz.bytes ≤ g.2)
    (ha : st = true → (g.at off).toNat % sz.bytes = 0) :
    ∃ m', (St E.σ r pc f it m).store E.cfg st sz (g.at off) v = .ok (St E.σ r pc f it m') ∧
      Rep E G (C.set k (.wr off sz v c)) m' := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hG
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hC
  exact ⟨_, store_ram (hE.ram k hk off sz.bytes (by cases sz <;> decide) hn) ha, write_rep hE hm hk hn v⟩

/-- Value of a load after extension. -/
def ldv (sg : Bool) (sz : Size) (v : Word) : Word := if sg then sz.sext v else v

theorem EX.ldr (hE : E.Ok img G) {sz sg rt a} {k off : Nat} {g : Seg} {c : Mm} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hea : ael a r pc = g.at off) (hn : off + sz.bytes ≤ g.2) (ha : alignOk img.profile sz g.1 off) (hrt : rt ≠ 15)
    (h : WP E G (upd (awb a r r) rt (spv rt (ldv sg sz (c.load sz off)))) (pc + len) f it C Q) :
    EX E G (.ldr sz sg rt a) len r pc f it C Q := by
  intro m hm
  have hb := hE.bound g (List.mem_of_getElem? hG)
  have : 0 < sz.bytes := by cases sz <;> decide
  refine ⟨_, _, _, _, _, m, ?_, hm, h⟩
  simp only [exec, addr_ea, hea, load_seg hE hm hG hC hn (not_strict hE hb (by omega) ha), addr_wb, ite_eq_right hrt]; rfl

theorem EX.ldrCode (hE : E.Ok img G) {sz sg rt a} {x v : Word}
    (hea : ael a r pc = x) (hk : codeHas img x sz.bytes = true) (ha : Nat.beq (x.toNat % sz.bytes) 0 = true)
    (hv : img.rom.read sz x = v) (hrt : rt ≠ 15)
    (h : WP E G (upd (awb a r r) rt (spv rt (ldv sg sz v))) (pc + len) f it C Q) :
    EX E G (.ldr sz sg rt a) len r pc f it C Q := by
  intro m hm
  refine ⟨_, _, _, _, _, m, ?_, hm, h⟩
  simp only [exec, addr_ea, hea, load_code hE hk (fun _ => Nat.eq_of_beq_eq_true ha), addr_wb, ite_eq_right hrt, hv]; rfl

theorem EX.str (hE : E.Ok img G) {sz rt a} {k off : Nat} {g : Seg} {c : Mm} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hea : ael a r pc = g.at off) (hn : off + sz.bytes ≤ g.2) (ha : alignOk img.profile sz g.1 off)
    (h : WP E G (awb a r r) (pc + len) f it (C.set k (.wr off sz (r rt) c)) Q) :
    EX E G (.str sz rt a) len r pc f it C Q := by
  intro m hm
  have hb := hE.bound g (List.mem_of_getElem? hG)
  have : 0 < sz.bytes := by cases sz <;> decide
  obtain ⟨m', h1, h2⟩ := store_seg (r := r) (pc := pc) (f := f) (it := it) hE hm (r rt) hG hC hn (not_strict hE hb (by omega) ha)
  refine ⟨_, _, _, _, _, m', ?_, h2, h⟩
  simp only [exec, addr_ea, hea]
  rw [show (St E.σ r pc f it m).r rt = r rt from rfl, h1]
  simp only [addr_wb]; rfl

/-! Several words at consecutive addresses of one segment. -/

def updl (r : Reg → Word) (c : Mm) (off : Nat) : List Reg → Reg → Word
  | [] => r
  | i :: is => updl (upd r i (c.load .w off)) c (off + 4) is

def wrl (c : Mm) (off : Nat) : List Word → Mm
  | [] => c
  | v :: vs => wrl (.wr off .w v c) (off + 4) vs

theorem seg_add4 {g : Seg} {off : Nat} : g.at off + 4 = g.at (off + 4) := by
  simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc]; rfl

theorem loadRegs_eq (hE : E.Ok img G) {m} (hm : Rep E G C m) {k : Nat} {g : Seg} {c : Mm} (hG : G[k]? = some g) (hC : C[k]? = some c) :
    ∀ (is : List Reg) (r : Reg → Word) (off : Nat), off + 4 * is.length ≤ g.2 → (g.1.toNat + off) % 4 = 0 →
      (St E.σ r pc f it m).loadRegs E.cfg (g.at off) is = .ok (St E.σ (updl r c off is) pc f it m) := by
  intro is
  induction is with
  | nil => intros; rfl
  | cons i is ih =>
    intro r off hn ha
    simp only [List.length_cons] at hn
    have hb := hE.bound g (List.mem_of_getElem? hG)
    rw [State.loadRegs, load_seg hE hm hG hC (sz := .w) (by simp; omega) (fun _ => by rw [Seg.at_toNat hb (by omega)]; exact ha)]
    simp only [seg_add4]
    exact ih (upd r i (c.load .w off)) (off + 4) (by omega) (by omega)

theorem storeWords_eq (hE : E.Ok img G) {k : Nat} {g : Seg} (hG : G[k]? = some g) :
    ∀ (vs : List Word) (C : List Mm) (c : Mm) (m : Mem) (off : Nat), Rep E G C m → C[k]? = some c →
      off + 4 * vs.length ≤ g.2 → (g.1.toNat + off) % 4 = 0 →
      ∃ m', (St E.σ r pc f it m).storeWords E.cfg (g.at off) vs = .ok (St E.σ r pc f it m') ∧
        Rep E G (C.set k (wrl c off vs)) m' := by
  intro vs
  induction vs with
  | nil =>
    intro C c m off hm hC _ _
    refine ⟨m, rfl, ?_⟩
    obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hC
    simpa [wrl] using hm
  | cons v vs ih =>
    intro C c m off hm hC hn ha
    simp only [List.length_cons] at hn
    have hb := hE.bound g (List.mem_of_getElem? hG)
    obtain ⟨m', h1, h2⟩ := store_seg (r := r) (pc := pc) (f := f) (it := it) hE hm (sz := .w) (st := true) (off := off) v hG hC (by simp; omega)
      (fun _ => by rw [Seg.at_toNat hb (by omega)]; exact ha)
    obtain ⟨hk', _⟩ := List.getElem?_eq_some_iff.1 hC
    obtain ⟨m'', h3, h4⟩ := ih _ (.wr off .w v c) m' (off + 4) h2 (by simp [hk']) (by omega) (by omega)
    refine ⟨m'', ?_, by simpa [wrl] using h4⟩
    rw [State.storeWords, h1]; simp only [seg_add4]; exact h3

theorem EX.ldrd (hE : E.Ok img G) {rt rt2 a} {k off : Nat} {g : Seg} {c : Mm} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hl : a.isLit = false) (hea : ael a r pc = g.at off) (hn : off + 8 ≤ g.2) (ha : (g.1.toNat + off) % 4 = 0)
    (h : WP E G (awb a r (updl r c off [rt, rt2])) (pc + len) f it C Q) :
    EX E G (.ldrd rt rt2 a) len r pc f it C Q := by
  intro m hm
  refine ⟨_, _, _, _, _, m, ?_, hm, h⟩
  simp only [exec, addr_ea, hea, hl, loadRegs_eq hE hm hG hC [rt, rt2] r off (by simpa using hn) ha, addr_wb]
  rfl

theorem EX.strd (hE : E.Ok img G) {rt rt2 a} {k off : Nat} {g : Seg} {c : Mm} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hea : ael a r pc = g.at off) (hn : off + 8 ≤ g.2) (ha : (g.1.toNat + off) % 4 = 0)
    (h : WP E G (awb a r r) (pc + len) f it (C.set k (wrl c off [r rt, r rt2])) Q) :
    EX E G (.strd rt rt2 a) len r pc f it C Q := by
  intro m hm
  obtain ⟨m', h1, h2⟩ := storeWords_eq (r := r) (pc := pc) (f := f) (it := it) hE hG [r rt, r rt2] C c m off hm hC (by simpa using hn) ha
  refine ⟨_, _, _, _, _, m', ?_, h2, h⟩
  simp only [exec, addr_ea, hea]
  rw [show (St E.σ r pc f it m).r = r from rfl, h1]; simp only [addr_wb]; rfl

/-- First address and new base of a multiple load or store of `n` words. -/
def mbase (db : Bool) (b : Word) (n : Nat) : Word := if db then b - BitVec.ofNat 32 (4 * n) else b
def mwb (db : Bool) (b : Word) (n : Nat) : Word := if db then b - BitVec.ofNat 32 (4 * n) else b + BitVec.ofNat 32 (4 * n)

theorem EX.stm (hE : E.Ok img G) {rn wb db rs} {k off : Nat} {g : Seg} {c : Mm} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hea : mbase db (r rn) rs.length = g.at off) (hn : off + 4 * rs.length ≤ g.2) (ha : (g.1.toNat + off) % 4 = 0)
    (h : WP E G (if wb then upd r rn (mwb db (r rn) rs.length) else r) (pc + len) f it (C.set k (wrl c off (rs.map r))) Q) :
    EX E G (.stm rn wb db rs) len r pc f it C Q := by
  intro m hm
  obtain ⟨m', h1, h2⟩ := storeWords_eq (r := r) (pc := pc) (f := f) (it := it) hE hG (rs.map r) C c m off hm hC (by simpa using hn) ha
  refine ⟨_, _, _, _, _, m', ?_, h2, h⟩
  simp only [exec]
  simp only [mbase] at hea
  rw [show (St E.σ r pc f it m).r = r from rfl, hea, h1]
  cases wb <;> cases db <;> simp only [↓reduceIte, Bool.false_eq_true] <;> (try simp only [Bool.false_eq_true, ↓reduceIte] at hea) <;> (try rw [← hea]) <;> first | rfl | (simp only [mwb, ↓reduceIte]; rfl)

theorem EX.ldm (hE : E.Ok img G) {rn wb db rs} {k off : Nat} {g : Seg} {c : Mm} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hea : mbase db (r rn) rs.length = g.at off) (hn : off + 4 * rs.length ≤ g.2) (ha : (g.1.toNat + off) % 4 = 0)
    (h : WP E G (if wb then upd (updl r c off rs) rn (mwb db (r rn) rs.length) else updl r c off rs) (pc + len) f it C Q) :
    EX E G (.ldm rn wb db rs false) len r pc f it C Q := by
  intro m hm
  refine ⟨_, _, _, _, _, m, ?_, hm, h⟩
  simp only [mbase] at hea
  simp only [exec, Bool.toNat_false, Nat.add_zero]
  rw [show (St E.σ r pc f it m).r = r from rfl, hea, loadRegs_eq hE hm hG hC rs r off hn ha]
  cases wb <;> cases db <;> simp only [↓reduceIte, Bool.false_eq_true] <;> (try simp only [Bool.false_eq_true, ↓reduceIte] at hea) <;> (try rw [← hea]) <;> first | rfl | (simp only [mwb, ↓reduceIte]; rfl)

theorem EX.ldmPc (hE : E.Ok img G) {rn wb db rs} {k off : Nat} {g : Seg} {c : Mm} {v t : Word} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hea : mbase db (r rn) (rs.length + 1) = g.at off) (hn : off + 4 * (rs.length + 1) ≤ g.2) (ha : (g.1.toNat + off) % 4 = 0)
    (he : c.load .w (off + 4 * rs.length) = v) (hv : v.getLsbD 0 = true) (ht : v &&& 0xFFFFFFFE#32 = t)
    (h : WP E G (if wb then upd (updl r c off rs) rn (mwb db (r rn) (rs.length + 1)) else updl r c off rs) t f it C Q) :
    EX E G (.ldm rn wb db rs true) len r pc f it C Q := by
  intro m hm
  refine ⟨_, _, _, _, _, m, ?_, hm, h⟩
  have hb := hE.bound g (List.mem_of_getElem? hG)
  simp only [mbase] at hea
  simp only [exec, Bool.toNat_true]
  rw [show (St E.σ r pc f it m).r = r from rfl, hea, loadRegs_eq hE hm hG hC rs r off (by omega) ha]
  have e : g.at off + BitVec.ofNat 32 (4 * rs.length) = g.at (off + 4 * rs.length) := by
    simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc]
  have key : ∀ r', (St E.σ r' pc f it m).load E.cfg true .w (g.at off + BitVec.ofNat 32 (4 * rs.length)) = .ok (v, St E.σ r' pc f it m) := by
    intro r'
    rw [e, load_seg hE hm hG hC (sz := .w) (by simp; omega) (fun _ => by rw [Seg.at_toNat hb (by omega)]; simp only [Size.bytes]; omega), he]
  simp only [↓reduceIte]
  cases wb
  · simp only [Bool.false_eq_true, ↓reduceIte, key]; exact bxTo_eq hE hv ht
  · have e2 : (if db = true then g.at off else g.at off + BitVec.ofNat 32 (4 * (rs.length + 1))) = mwb db (r rn) (rs.length + 1) := by
      cases db <;> simp only [↓reduceIte, Bool.false_eq_true] at hea <;> simp only [mwb, ← hea, ↓reduceIte, Bool.false_eq_true]
    simp only [↓reduceIte, e2]
    have : State.setR (St E.σ (updl r c off rs) pc f it m) rn (mwb db (r rn) (rs.length + 1)) =
      St E.σ (upd (updl r c off rs) rn (mwb db (r rn) (rs.length + 1))) pc f it m := rfl
    rw [this, key]; exact bxTo_eq hE hv ht

theorem EX.ldrPc (hE : E.Ok img G) {sg a} {k off : Nat} {g : Seg} {c : Mm} {v t : Word} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hea : ael a r pc = g.at off) (hn : off + 4 ≤ g.2) (ha : (g.1.toNat + off) % 4 = 0)
    (he : ldv sg .w (c.load .w off) = v) (hv : v.getLsbD 0 = true) (ht : v &&& 0xFFFFFFFE#32 = t)
    (h : WP E G (awb a r r) t f it C Q) : EX E G (.ldr .w sg 15 a) len r pc f it C Q := by
  intro m hm
  have hb := hE.bound g (List.mem_of_getElem? hG)
  have he' : c.load .w off = v := by cases sg <;> exact he
  have e4 : (g.at off).toNat % 4 = 0 := by rw [Seg.at_toNat hb (by omega)]; exact ha
  refine ⟨_, _, _, _, _, m, ?_, hm, h⟩
  simp only [exec, addr_ea, hea, load_seg hE hm hG hC (sz := .w) (by simpa using hn) (fun _ => e4), addr_wb, ↓reduceIte, e4, he']
  exact bxTo_eq hE hv ht

theorem EX.tb (hE : E.Ok img G) {half rn rm} {x v t : Word}
    (hea : gt r pc rn + (if half then r rm <<< 1 else r rm) = x)
    (hk : codeHas img x (if half then Size.h else Size.b).bytes = true)
    (ha : Nat.beq (x.toNat % (if half then Size.h else Size.b).bytes) 0 = true)
    (hv : img.rom.read (if half then Size.h else Size.b) x = v) (ht : pc + 4 + (v <<< 1) = t)
    (h : WP E G r t f it C Q) : EX E G (.tb half rn rm) len r pc f it C Q := by
  intro m hm
  refine ⟨_, _, _, _, _, m, ?_, hm, h⟩
  have := load_code (r := r) (pc := pc) (f := f) (it := it) (m := m) (st := E.cfg.strict) hE hk (fun _ => Nat.eq_of_beq_eq_true ha)
  simp only [exec]
  rw [show (St E.σ r pc f it m).get rn + (if half = true then (St E.σ r pc f it m).r rm <<< 1 else (St E.σ r pc f it m).r rm) = x from hea, this]
  simp only [hv, ← ht]; rfl

/-! ### Forms with a decided or named condition, for the executor -/

theorem EX.bT {c d} (hc : c.holds f = true) (h : WP E G r (pc + 4 + d) f it C Q) : EX E G (.b c d) len r pc f it C Q :=
  EX.b (fun _ => h) (fun h' => by rw [hc] at h'; cases h')
theorem EX.bF {c d} (hc : (c.holds f = true) = False) (h : WP E G r (pc + len) f it C Q) : EX E G (.b c d) len r pc f it C Q :=
  EX.b (fun h' => (hc ▸ h').elim) (fun _ => h)
theorem EX.bS {c d} {P : Prop} (hc : (c.holds f = true) = P) (h1 : P → WP E G r (pc + 4 + d) f it C Q)
    (h2 : ¬ P → WP E G r (pc + len) f it C Q) : EX E G (.b c d) len r pc f it C Q :=
  EX.b (fun h => h1 (hc ▸ h)) (fun h => h2 (by rw [← hc, h]; simp))
theorem EX.cbzT {nz rn d} (hc : ((r rn == 0) != nz) = true) (h : WP E G r (pc + 4 + d) f it C Q) :
    EX E G (.cbz nz rn d) len r pc f it C Q := EX.cbz (fun _ => h) (fun h' => by rw [hc] at h'; cases h')
theorem EX.cbzF {nz rn d} (hc : (((r rn == 0) != nz) = true) = False) (h : WP E G r (pc + len) f it C Q) :
    EX E G (.cbz nz rn d) len r pc f it C Q := EX.cbz (fun h' => (hc ▸ h').elim) (fun _ => h)
theorem EX.cbzS {nz rn d} {P : Prop} (hc : (((r rn == 0) != nz) = true) = P) (h1 : P → WP E G r (pc + 4 + d) f it C Q)
    (h2 : ¬ P → WP E G r (pc + len) f it C Q) : EX E G (.cbz nz rn d) len r pc f it C Q :=
  EX.cbz (fun h => h1 (hc ▸ h)) (fun h => h2 (by rw [← hc, h]; simp))

theorem WP.itT (hE : E.Ok img G) {i} (hi : instr img pc = some (i, len)) {c : Cond} {it' : BitVec 8}
    (h0 : it ≠ 0) (hok : i.itOk (len == 2) (it &&& 15 == 8) = true) (hb : i.isBkpt = false)
    (hc : condOf (it >>> 4).toNat = c) (ha : itAdvance it = it') (hp : c.holds f = true)
    (h : EX E G (itInstr i len) len r pc f it' C Q) : WP E G r pc f it C Q :=
  WP.itx hE hi h0 hok hb hc ha (fun _ => h) (fun h' => by rw [hp] at h'; cases h')
theorem WP.itF (hE : E.Ok img G) {i} (hi : instr img pc = some (i, len)) {c : Cond} {it' : BitVec 8}
    (h0 : it ≠ 0) (hok : i.itOk (len == 2) (it &&& 15 == 8) = true) (hb : i.isBkpt = false)
    (hc : condOf (it >>> 4).toNat = c) (ha : itAdvance it = it') (hp : (c.holds f = true) = False)
    (h : WP E G r (pc + len) f it' C Q) : WP E G r pc f it C Q :=
  WP.itx hE hi h0 hok hb hc ha (fun h' => (hp ▸ h').elim) (fun _ => h)
theorem WP.itS (hE : E.Ok img G) {i} (hi : instr img pc = some (i, len)) {c : Cond} {it' : BitVec 8}
    (h0 : it ≠ 0) (hok : i.itOk (len == 2) (it &&& 15 == 8) = true) (hb : i.isBkpt = false)
    (hc : condOf (it >>> 4).toNat = c) (ha : itAdvance it = it') {P : Prop} (hp : (c.holds f = true) = P)
    (h1 : P → EX E G (itInstr i len) len r pc f it' C Q)
    (h2 : ¬ P → WP E G r (pc + len) f it' C Q) : WP E G r pc f it C Q :=
  WP.itx hE hi h0 hok hb hc ha (fun h => h1 (hp ▸ h)) (fun h => h2 (by rw [← hp, h]; simp))

/-- A register instruction under a condition `P`, as a value. -/
theorem WP.itV (hE : E.Ok img G) {i} (hi : instr img pc = some (i, len)) {c : Cond} {it' : BitVec 8}
    (h0 : it ≠ 0) (hok : i.itOk (len == 2) (it &&& 15 == 8) = true) (hb : i.isBkpt = false)
    (hc : condOf (it >>> 4).toNat = c) (ha : itAdvance it = it') {P : Prop} [Decidable P] (hp : (c.holds f = true) = P)
    {rd : Reg} {v : Word} {f' : Flags}
    (hx : ∀ Q, WP E G (upd r rd v) (pc + len) f' it' C Q → EX E G (itInstr i len) len r pc f it' C Q)
    (h : WP E G (upd r rd (if P then v else r rd)) (pc + len) (if P then f' else f) it' C Q) :
    WP E G r pc f it C Q := by
  refine WP.itS hE hi h0 hok hb hc ha hp (fun hh => hx Q ?_) (fun hh => ?_)
  · simpa [hh] using h
  · have e : upd r rd (r rd) = r := by funext k; simp only [upd]; split <;> simp_all
    simpa [hh, e] using h

/-- Load with the value given. -/
theorem EX.ldrV (hE : E.Ok img G) {sz sg rt a} {k off : Nat} {g : Seg} {c : Mm} {v : Word} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hea : ael a r pc = g.at off) (hn : off + sz.bytes ≤ g.2) (ha : alignOk img.profile sz g.1 off) (hrt : rt ≠ 15)
    (hv : c.load sz off = v)
    (h : WP E G (upd (awb a r r) rt (spv rt (ldv sg sz v))) (pc + len) f it C Q) :
    EX E G (.ldr sz sg rt a) len r pc f it C Q := by
  subst hv; exact EX.ldr hE hG hC hea hn ha hrt h

theorem load_skip {o off : Nat} {s sz : Size} {v x : Word} {m : Mm} (h : o + s.bytes ≤ off ∨ off + sz.bytes ≤ o)
    (hx : m.load sz off = x) : (Mm.wr o s v m).load sz off = x := by
  rw [Mm.load_eq, rdf_wr_ne h, ← Mm.load_eq]; exact hx
theorem load_same {o off : Nat} {s sz : Size} {v : Word} {m : Mm} (h : o = off) (hs : s = sz) :
    (Mm.wr o s v m).load sz off = sz.trunc v := by
  subst h hs; rw [Mm.load_eq, rdf_wr_same]
theorem load_ite {o off : Nat} {v x : Word} {m : Mm} (hx : m.load .b off = x) :
    (Mm.wr o .b v m).load .b off = if o = off then Size.b.trunc v else x := by
  split
  · rename_i h; exact load_same h rfl
  · rename_i h; exact load_skip (by simp only [Size.bytes]; omega) hx

/-- `EX.test` in the shape of an instruction that writes a register. -/
theorem EX.testU {op rn o} (h : WP E G (upd r 0 (r 0)) (pc + len) (op.flags f (gt r pc rn) (oval o r pc f.c) (ocar o r pc f.c)) it C Q) :
    EX E G (.test op rn o) len r pc f it C Q := by
  have e : upd r 0 (r 0) = r := by funext k; simp only [upd]; split <;> simp_all
  rw [e] at h; exact EX.test h

/-- Load from a table in the image at an index that is not known: every place it can read is flash, and aligned. -/
theorem EX.ldrTab (hE : E.Ok img G) {sz sg rt a} {k i : Word} {n : Nat} (hea : ael a r pc = i + k)
    (hi : i.toNat < n) (hs : i.toNat % sz.bytes = 0)
    (hk : ∀ j < n, j % sz.bytes = 0 → codeHas img (BitVec.ofNat 32 j + k) sz.bytes = true ∧ (BitVec.ofNat 32 j + k).toNat % sz.bytes = 0)
    (hrt : rt ≠ 15)
    (h : WP E G (upd (awb a r r) rt (spv rt (ldv sg sz (img.rom.read sz (i + k))))) (pc + len) f it C Q) :
    EX E G (.ldr sz sg rt a) len r pc f it C Q := by
  have h2 := hk i.toNat hi hs
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h2
  exact EX.ldrCode hE hea h2.1 (by rw [h2.2]; rfl) rfl hrt h

/-! ### Exclusive accesses

The local monitor is part of the environment: `E.mon x` is `E` with the monitor in state `x`. A rule that changes it leaves the
goal for the new environment. -/

/-- `EX` for an instruction that changes the exclusive monitor. -/
def EXmon (E : Env) (G : List Seg) (i : Instr) (len : Word) (r : Reg → Word) (pc : Word) (f : Flags) (it : BitVec 8)
    (C : List Mm) (Q : (Reg → Word) → List Mm → Prop) : Prop :=
  ∀ m, Rep E G C m → ∃ x r' pc' f' it' C' m', exec E.cfg i len (St E.σ r pc f it m) = .next (St (E.mon x).σ r' pc' f' it' m') ∧
    Rep E G C' m' ∧ WP (E.mon x) G r' pc' f' it' C' Q

theorem WP.exMon (hE : E.Ok img G) {i} (hi : instr img pc = some (i, len)) (h : EXmon E G i len r pc f 0 C Q) :
    WP E G r pc f 0 C Q :=
  WP.stepMon hE hi fun m hm => by
    obtain ⟨x, r', pc', f', it', C', m', h1, h2⟩ := h m hm
    exact ⟨x, r', pc', f', it', C', m', by rw [← h1]; simp [issue, St], h2⟩

/-- Exclusive accesses need natural alignment on every profile. -/
theorem seg_al {g : Seg} {off : Nat} {sz : Size} (hb : g.1.toNat + g.2 < 2 ^ 32) (hn : off + sz.bytes ≤ g.2)
    (ha : (g.1.toNat + off) % sz.bytes = 0) : (g.at off).toNat % sz.bytes = 0 := by
  have : 0 < sz.bytes := by cases sz <;> decide
  rw [Seg.at_toNat hb (by omega)]; exact ha

/-- LDREX, LDREXB, LDREXH: the load, and the monitor remembers address and size. -/
theorem EXmon.ldrex (hE : E.Ok img G) {sz rt rn d} {k off : Nat} {g : Seg} {c : Mm} {v : Word} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hea : r rn + d = g.at off) (hn : off + sz.bytes ≤ g.2) (ha : (g.1.toNat + off) % sz.bytes = 0) (hv : c.load sz off = v)
    (h : WP (E.mon (some (g.at off, sz))) G (upd r rt v) (pc + len) f it C Q) :
    EXmon E G (.ldrex sz rt rn d) len r pc f it C Q := by
  intro m hm
  have hb := hE.bound g (List.mem_of_getElem? hG)
  refine ⟨_, _, _, _, _, _, m, ?_, hm, h⟩
  simp only [exec]
  rw [show (St E.σ r pc f it m).r rn + d = g.at off from hea, load_seg hE hm hG hC hn (fun _ => seg_al hb hn ha), hv]; rfl

/-- STREX, STREXB, STREXH to the address and with the size of the open LDREX: the store happens and the result is 0. -/
theorem EXmon.strex (hE : E.Ok img G) {sz rd rt rn d} {k off : Nat} {g : Seg} {c : Mm} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hea : r rn + d = g.at off) (hn : off + sz.bytes ≤ g.2) (ha : (g.1.toNat + off) % sz.bytes = 0)
    (hx : E.σ.excl = some (g.at off, sz))
    (h : WP (E.mon none) G (upd r rd 0) (pc + len) f it (C.set k (.wr off sz (r rt) c)) Q) :
    EXmon E G (.strex sz rd rt rn d) len r pc f it C Q := by
  intro m hm
  have hb := hE.bound g (List.mem_of_getElem? hG)
  have hal := seg_al hb hn ha
  obtain ⟨m', h1, h2⟩ := store_seg (r := r) (pc := pc) (f := f) (it := it) hE hm (r rt) hG hC hn (fun _ => hal)
  refine ⟨_, _, _, _, _, _, m', ?_, h2, h⟩
  simp only [exec]
  rw [show (St E.σ r pc f it m).r rn + d = g.at off from hea, show (St E.σ r pc f it m).excl = _ from hx,
    show (St E.σ r pc f it m).r rt = r rt from rfl, h1]
  simp only [hal, ne_eq, not_true_eq_false, ↓reduceIte]; rfl

/-- STREX with the monitor closed: no store, the result is 1. The address is checked for alignment first. -/
theorem EX.strexNone (hE : E.Ok img G) {sz rd rt rn d} {k off : Nat} {g : Seg} (hG : G[k]? = some g)
    (hea : r rn + d = g.at off) (hn : off + sz.bytes ≤ g.2) (ha : (g.1.toNat + off) % sz.bytes = 0)
    (hx : E.σ.excl = none)
    (h : WP E G (upd r rd 1) (pc + len) f it C Q) :
    EX E G (.strex sz rd rt rn d) len r pc f it C Q := by
  intro m hm
  have hb := hE.bound g (List.mem_of_getElem? hG)
  have hal := seg_al hb hn ha
  refine ⟨_, _, _, _, _, m, ?_, hm, h⟩
  simp only [exec]
  rw [show (St E.σ r pc f it m).r rn + d = g.at off from hea, show (St E.σ r pc f it m).excl = _ from hx]
  simp only [hal, ne_eq, not_true_eq_false, ↓reduceIte]; rfl

theorem EXmon.clrex (h : WP (E.mon none) G r (pc + len) f it C Q) : EXmon E G .clrex len r pc f it C Q :=
  fun m hm => ⟨_, _, _, _, _, _, m, rfl, hm, h⟩

end CortexM.Prove
