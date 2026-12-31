import CortexM.Prove.Rules
import CortexM.Machine.AnyData
/-!
From `MeetsContract` to a goal about symbolic states, once for all functions.
-/
namespace CortexM.Prove
open CortexM.Machine CC2Lean

/-- Segments of a call: data of the image, stack (lowest address `b`), regions. -/
def segs (img : Image) (g : Signature) (b : Word) (as : List Word) (bss : List (List Byte)) : List Seg :=
  img.data.map (fun c => (c.base, c.size)) ++
    (b, g.stack + g.argBytes) :: List.zipWith (fun a bs => (a, bs.length)) as bss

/-- Argument words on the stack. -/
def putArgs (stack : Nat) (ws : List (Nat × Word)) (m : Mm) : Mm :=
  ws.foldr (fun w m => if w.1 < 4 then m else .wr (stack + 4 * (w.1 - 4)) .w w.2 m) m

def conts (img : Image) (g : Signature) (ws : List (Nat × Word)) (fS : Nat → Byte) (bss : List (List Byte)) : List Mm :=
  img.data.map (fun c => .base c.byte) ++
    putArgs g.stack ws (.base fS) :: bss.map fun bs => .base fun j => bs.getD j 0

/-- Unknown contents `fD k` for the `k`-th chunk of data. -/
def dataAny (fD : Nat → Nat → Byte) : Nat → List Chunk → List Mm
  | _, [] => []
  | k, _ :: cs => .base (fD k) :: dataAny fD (k + 1) cs

/-- `conts` with unknown contents of the image's data. -/
def contsAny (img : Image) (g : Signature) (ws : List (Nat × Word)) (fD : Nat → Nat → Byte) (fS : Nat → Byte) (bss : List (List Byte)) : List Mm :=
  dataAny fD 0 img.data ++ putArgs g.stack ws (.base fS) :: bss.map fun bs => .base fun j => bs.getD j 0

theorem dataAny_length {fD k} {cs : List Chunk} : (dataAny fD k cs).length = cs.length := by
  induction cs generalizing k <;> simp [dataAny, *]

theorem dataAny_get {fD k} {cs : List Chunk} {j : Nat} (h : j < (dataAny fD k cs).length) : (dataAny fD k cs)[j] = .base (fD (k + j)) := by
  induction cs generalizing k j with
  | nil => simp [dataAny] at h
  | cons c cs ih =>
    cases j with
    | zero => rfl
    | succ j => simp only [dataAny, List.getElem_cons_succ]; rw [ih]; congr 2; omega

/-- `resultOf` on registers. -/
def resR (res : Option (Nat × Bool)) (r : Reg → Word) : BitVec 64 :=
  match res with
  | none => 0
  | some (8, _) => r 1 ++ r 0
  | some (n, _) => ((r 0).setWidth (8 * n)).setWidth 64

/-- Regions that are not writable hold the bytes of the input. -/
def roOk : List Param → List (List Byte) → List Mm → Prop
  | .int _ _ :: ps, bs, cs => roOk ps bs cs
  | .region w :: ps, b :: bs, c :: cs => (w = false → ∀ j < b.length, c.get j = b.getD j 0) ∧ roOk ps bs cs
  | _, _, _ => True

/-- What is left to show at the return address. -/
structure Post (img : Image) (g : Signature) (c : Contract) (vs : List (BitVec 64)) (bss : List (List Byte))
    (r r' : Reg → Word) (C' : List Mm) : Prop where
  saved : r' 4 = r 4 ∧ r' 5 = r 5 ∧ r' 6 = r 6 ∧ r' 7 = r 7 ∧ r' 8 = r 8 ∧ r' 9 = r 9 ∧ r' 10 = r 10 ∧ r' 11 = r 11 ∧ r' 13 = r 13
  extended : ∀ x ∈ g.result, x.1 < 4 → r' 0 = extend x.1 x.2 (resR g.result r')
  post : c.post ⟨vs, bss⟩ ⟨resR g.result r',
    List.zipWith (fun (m : Mm) bs => (List.range bs.length).map m.get) (C'.drop (img.data.length + 1)) bss⟩ = true
  ro : roOk g.params bss (C'.drop (img.data.length + 1))

theorem kindIn_all {R : List Region} {a : Word} {n : Nat} {K : Kind} (h : ∃ g ∈ R, g.covers a n = true)
    (hK : ∀ g ∈ R, g.covers a n = true → g.kind = K) : kindIn R a n = some K := by
  induction R with
  | nil => simp at h
  | cons x xs ih =>
    simp only [kindIn]
    split
    · rename_i hx; rw [hK x (by simp) hx]
    · rename_i hx
      apply ih
      · obtain ⟨g, hg, hc⟩ := h
        rcases List.mem_cons.1 hg with rfl | hg
        · exact absurd hc hx
        · exact ⟨g, hg, hc⟩
      · exact fun g hg => hK g (by simp [hg])

theorem kindIn_append {R S : List Region} {a : Word} {n : Nat} {K : Kind} (h : ∃ g ∈ R, g.covers a n = true)
    (hK : ∀ g ∈ R, g.kind = K) : kindIn (R ++ S) a n = some K := by
  induction R with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.cons_append, kindIn]
    split
    · rw [hK x (by simp)]
    · rename_i hx
      apply ih
      · obtain ⟨g, hg, hc⟩ := h
        rcases List.mem_cons.1 hg with rfl | hg
        · exact absurd hc hx
        · exact ⟨g, hg, hc⟩
      · exact fun g hg => hK g (by simp [hg])

theorem read_byte (m : Mem) (a : Word) {i : Nat} (hi : i < 4) :
    (m.read .w a).extractLsb' (8 * i) 8 = m (a + BitVec.ofNat 32 i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [Mem.read, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and, BitVec.add_zero,
      Nat.mul_zero, Nat.zero_add]
  · simp [hj]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega

variable {img : Image} {g : Signature} {b ret : Word} {as : List Word} {vs : List (BitVec 64)} {bss : List (List Byte)}

theorem rng (hr : g.stack ≤ (b + BitVec.ofNat 32 g.stack).toNat) (h32 : g.stack < 2 ^ 32) :
    (b + BitVec.ofNat 32 g.stack).toNat - g.stack = b.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32] at *; have := b.isLt; omega

theorem segs_ranges (hr : g.stack ≤ (b + BitVec.ofNat 32 g.stack).toNat) (h32 : g.stack < 2 ^ 32) :
    ranges img g ⟨vs, bss⟩ ⟨as, b + BitVec.ofNat 32 g.stack, ret⟩ =
      img.code.map Chunk.range ++ (segs img g b as bss).map fun s => (s.1.toNat, s.2) := by
  simp only [ranges, segs, Layout.stack, Layout.regions, List.map_append, List.map_map, List.map_cons, List.append_assoc,
    rng hr h32, List.map_zipWith]
  rfl

theorem ok_of_fits (h32 : g.stack < 2 ^ 32) {s : State}
    (hf : Fits img g ⟨vs, bss⟩ ⟨as, b + BitVec.ofNat 32 g.stack, ret⟩) (ht : s.sys.ipsr = 0) :
    Env.Ok ⟨callConfig img g ⟨vs, bss⟩ ⟨as, b + BitVec.ofNat 32 g.stack, ret⟩, ret, s, s.mem⟩ img (segs img g b as bss) := by
  have hR := segs_ranges (img := img) (g := g) (b := b) (as := as) (bss := bss) (vs := vs) (ret := ret) hf.room h32
  have hB := hf.bounded; have hA := hf.apart; have hS := hf.ret
  rw [hR] at hB hA hS
  have hcode : ∀ a n, 0 < n → codeHas img a n = true → ∃ c ∈ img.code, Region.covers ⟨c.base, c.size, .rom⟩ a n = true := by
    intro a n _ h; simpa [codeHas] using h
  have hregs : (callConfig img g ⟨vs, bss⟩ ⟨as, b + BitVec.ofNat 32 g.stack, ret⟩).regions =
      img.code.map (fun c => ⟨c.base, c.size, .rom⟩) ++ (segs img g b as bss).map fun s => ⟨s.1, s.2, .ram false⟩ := by
    simp only [callConfig, segs, List.map_append, List.map_map, List.map_cons, List.append_assoc, Layout.stack, rng hf.room h32,
      List.map_zipWith]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  have hAp := List.pairwise_append.1 hA
  constructor
  · rfl
  · rfl
  · rfl
  · rfl
  · intro a n hn h
    simp only [Config.kindAt, hregs]
    obtain ⟨c, hc, h⟩ := hcode a n hn h
    exact kindIn_append ⟨_, List.mem_map_of_mem hc, h⟩ (by simp)
  · intro k hk off n hn ho
    have hbk := hB ((segs img g b as bss)[k].1.toNat, (segs img g b as bss)[k].2)
      (by simp only [List.mem_append]; right; exact List.mem_map_of_mem (f := fun s : Seg => (s.1.toNat, s.2)) (List.getElem_mem hk))
    have ea := Seg.at_toNat (g := (segs img g b as bss)[k]) (j := off) hbk (by omega)
    simp only [Config.kindAt, hregs]
    apply kindIn_all
    · refine ⟨⟨(segs img g b as bss)[k].1, (segs img g b as bss)[k].2, .ram false⟩, ?_, ?_⟩
      · simp only [List.mem_append]; right
        exact List.mem_map_of_mem (f := fun s : Seg => (⟨s.1, s.2, .ram false⟩ : Region)) (List.getElem_mem hk)
      · simp only [Region.covers, ea, decide_eq_true_eq]; omega
    · intro r hr hc
      rcases List.mem_append.1 hr with hr | hr
      · exfalso
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hr
        have := hAp.2.2 _ (List.mem_map_of_mem hcm) _ (List.mem_map_of_mem (f := fun s : Seg => (s.1.toNat, s.2)) (List.getElem_mem hk))
        simp only [Region.covers, ea, decide_eq_true_eq] at hc
        simp only [Range.apart, Chunk.range] at this
        omega
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hr; rfl
  · intro s hs
    exact hB (s.1.toNat, s.2) (by simp only [List.mem_append]; right; exact List.mem_map_of_mem (f := fun s : Seg => (s.1.toNat, s.2)) hs)
  · have key : ∀ j k (hj : j < (segs img g b as bss).length) (hk : k < (segs img g b as bss).length), j < k →
        ∀ x < (segs img g b as bss)[j].2, ∀ y < (segs img g b as bss)[k].2,
        (segs img g b as bss)[j].1.toNat + x ≠ (segs img g b as bss)[k].1.toNat + y := by
      intro j k hj hk hjk x hx y hy
      have := List.pairwise_iff_getElem.1 hAp.2.1 j k (by simpa using hj) (by simpa using hk) hjk
      simp only [List.getElem_map, Range.apart] at this
      omega
    intro j k hj hk hjk x hx y hy
    rcases Nat.lt_or_gt_of_ne hjk with h | h
    · exact key j k hj hk h x hx y hy
    · exact (key k j hk hj h y hy x hx).symm
  · exact hS.1
  · intro a n hn h he
    obtain ⟨c, hc, h⟩ := hcode a n hn h
    apply hS.2.2 c.range (by simp only [List.mem_append]; left; exact List.mem_map_of_mem hc)
    simp only [Region.covers, decide_eq_true_eq] at h
    simp only at he; subst he
    simp only [Range.has, Chunk.range]; omega
  · exact ht

theorem putArgs_get {m : Mem} {b : Word} {stack : Nat} {ws : List (Nat × Word)} {n : Nat} (hb : b.toNat + n < 2 ^ 32)
    (h : ∀ w ∈ ws, ¬ w.1 < 4 → stack + 4 * (w.1 - 4) + 4 ≤ n ∧
      m.read .w (b + BitVec.ofNat 32 (stack + 4 * (w.1 - 4))) = w.2) {j : Nat} (hj : j < n) :
    (putArgs stack ws (.base fun j => m (b + BitVec.ofNat 32 j))).get j = m (b + BitVec.ofNat 32 j) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have ih := ih (fun w hw => h w (by simp [hw]))
    simp only [putArgs, List.foldr_cons] at *
    split
    · exact ih
    · rename_i h4
      obtain ⟨h1, h2⟩ := h w (by simp) h4
      simp only [Mm.get]
      have e4 : Size.w.bytes = 4 := rfl
      by_cases hin : stack + 4 * (w.1 - 4) ≤ j ∧ j < stack + 4 * (w.1 - 4) + Size.w.bytes
      · rw [ite_eq_left hin, ← h2, read_byte _ _ (by omega)]; congr 1
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      · rw [ite_eq_right hin]; exact ih

theorem conts_length {fS ws} : (conts img g ws fS bss).length = img.data.length + 1 + bss.length := by
  simp [conts]; omega
theorem segs_length (h : as.length = bss.length) : (segs img g b as bss).length = img.data.length + 1 + bss.length := by
  simp [segs, h]; omega

theorem segs_region (h : as.length = bss.length) {k : Nat} (hk : k < bss.length) :
    (segs img g b as bss)[img.data.length + 1 + k]'(by rw [segs_length h]; omega) = (as[k], bss[k].length) := by
  simp only [segs]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_map]
  have e : img.data.length + 1 + k - img.data.length = k + 1 := by omega
  simp only [e, List.getElem_cons_succ, List.getElem_zipWith]

theorem region_has {m : Mem} {s : State} {a : Word} :
    ∀ (ps : List Param) (as : List Word) (bss : List (List Byte)) (cs : List Mm) (vs : List (BitVec 64)),
      typed ps vs bss = true → as.length = bss.length → cs.length = bss.length → roOk ps bss cs →
      (∀ k (h1 : k < as.length) (h2 : k < bss.length) (h3 : k < cs.length), ∀ j < bss[k].length,
        as[k].toNat + bss[k].length < 2 ^ 32 ∧ m (as[k] + BitVec.ofNat 32 j) = cs[k].get j ∧ s.mem (as[k] + BitVec.ofNat 32 j) = bss[k].getD j 0) →
      (∀ r ∈ writable ps (List.zipWith (fun (a : Word) (bs : List Byte) => (a.toNat, bs.length)) as bss), ¬ Range.has r a.toNat) →
      (∃ r ∈ List.zipWith (fun (a : Word) (bs : List Byte) => ((a.toNat, bs.length) : Range)) as bss, Range.has r a.toNat) → m a = s.mem a := by
  intro ps
  induction ps with
  | nil => 
    intro as bss cs vs ht ha hc _ _ _ hx
    cases vs <;> cases bss <;> simp_all [typed]
  | cons p ps ih =>
    intro as bss cs vs ht ha hc hro hk hw hx
    cases p with
    | int n sg =>
      cases vs with
      | nil => simp [typed] at ht
      | cons v vs => 
        simp only [typed, Bool.and_eq_true] at ht
        exact ih as bss cs vs ht.2 ha hc hro hk (by cases bss <;> simpa [writable] using hw) hx
    | region w =>
      cases bss with
      | nil => simp [typed] at ht
      | cons bs bss =>
        cases as with
        | nil => simp at ha
        | cons a0 as =>
          cases cs with
          | nil => simp at hc
          | cons c0 cs =>
            simp only [roOk] at hro
            simp only [List.zipWith_cons_cons, List.mem_cons, exists_eq_or_imp] at hx
            rcases hx with hx | hx
            · cases w
              · have h0 := hk 0 (by simp) (by simp) (by simp) (a.toNat - a0.toNat) (by simp only [Range.has] at hx; simp only [List.getElem_cons_zero]; omega)
                simp only [List.getElem_cons_zero] at h0
                simp only [Range.has] at hx
                have e : a0 + BitVec.ofNat 32 (a.toNat - a0.toNat) = a := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := a.isLt; omega
                rw [e] at h0
                rw [h0.2.1, h0.2.2, hro.1 rfl _ (by omega)]
              · exact absurd hx (hw _ (by simp [writable]))
            · refine ih as bss cs vs (by simpa [typed] using ht) (by simpa using ha) (by simpa using hc) hro.2 ?_ ?_ hx
              · intro k h1 h2 h3 j hj
                have := hk (k + 1) (by simpa using h1) (by simpa using h2) (by simpa using h3) j (by simpa using hj)
                simpa using this
              · intro r hr; apply hw; cases w <;> simp [writable, hr]

/-- One call, with contents `D` of the image's data. -/
theorem call_of {c : Contract} (h32 : g.stack < 2 ^ 32)
    {i : In} {l : Layout} {s : State} (D : List Mm) (hDl : D.length = img.data.length)
    (hD : ∀ k (h : k < img.data.length) (h' : k < D.length), ∀ j < img.data[k].size, s.mem (img.data[k].base + BitVec.ofNat 32 j) = D[k].get j)
    (H : ∀ (vs : List (BitVec 64)) (bss : List (List Byte)) (as : List Word) (b : Word) (E : Env) (r : Reg → Word) (f : Flags)
      (fS : Nat → Byte), c.pre ⟨vs, bss⟩ = true → typed g.params vs bss = true → as.length = bss.length →
      E.Ok img (segs img g b as bss) → (b.toNat + g.stack) % 8 = 0 → 0 ∉ as → 
      (∀ w ∈ place g.params vs as 0, ∀ h : w.1 < 4, r ⟨w.1, by omega⟩ = w.2) →
      r 13 = b + BitVec.ofNat 32 g.stack → r 14 = E.stop + 1 →
      WP E (segs img g b as bss) r img.entry f 0 (D ++ putArgs g.stack (place g.params vs as 0) (.base fS) :: bss.map fun bs => .base fun j => bs.getD j 0) (Post img g c vs bss r))
    (hp : c.pre i = true) (hf : Fits img g i l) (he : EntryAnyData img g i l s) :
    ∃ n s', run (callConfig img g i l) l.ret n s = .done s' ∧ Exit img g c i l s s' := by
  obtain ⟨vs, bss⟩ := i
  obtain ⟨as, sp, ret⟩ := l
  obtain ⟨b, rfl⟩ : ∃ b, sp = b + BitVec.ofNat 32 g.stack := ⟨sp - BitVec.ofNat 32 g.stack, by rw [BitVec.sub_add_cancel]⟩
  have hR := segs_ranges (img := img) (g := g) (b := b) (as := as) (bss := bss) (vs := vs) (ret := ret) hf.room h32
  have ha : as.length = bss.length := hf.addrs
  have hOk := ok_of_fits h32 hf he.thread
  have hb8 : (b.toNat + g.stack) % 8 = 0 := by
    have := hf.aligned; have := rng hf.room h32; have := hf.room; simp only at *; omega
  have hW := H vs bss as b _ s.r s.f (fun j => s.mem (b + BitVec.ofNat 32 j)) hp hf.typed ha hOk hb8 hf.nonnull
    (fun w hw h => by have := he.args w hw; simpa [holds, h] using this) he.sp he.lr
  have hBd := hOk.bound
  have hstk : (b, g.stack + g.argBytes) ∈ segs img g b as bss := by simp [segs]
  have hRep : Rep ⟨callConfig img g ⟨vs, bss⟩ ⟨as, b + BitVec.ofNat 32 g.stack, ret⟩, ret, s, s.mem⟩ (segs img g b as bss)
      (D ++ putArgs g.stack (place g.params vs as 0) (.base fun j => s.mem (b + BitVec.ofNat 32 j)) :: bss.map fun bs => .base fun j => bs.getD j 0) s.mem := by
    have hl : (D ++ putArgs g.stack (place g.params vs as 0) (.base fun j => s.mem (b + BitVec.ofNat 32 j)) :: bss.map fun bs => .base fun j => bs.getD j 0).length =
        img.data.length + 1 + bss.length := by simp [hDl]; omega
    refine ⟨by rw [hl, segs_length ha], ?_, fun _ _ => rfl⟩
    intro k hk j hj
    rw [segs_length ha] at hk
    rcases Nat.lt_trichotomy k img.data.length with h | h | h
    · simp only [segs] at hj ⊢
      rw [List.getElem_append_left (by simpa using h)] at hj
      rw [List.getElem_append_left (by simpa using h), List.getElem_append_left (by omega)]
      simp only [List.getElem_map] at hj ⊢
      exact hD k h (by omega) j hj
    · subst h
      simp only [segs] at hj ⊢
      rw [List.getElem_append_right (by simp)] at hj
      rw [List.getElem_append_right (by simp), List.getElem_append_right (by omega)]
      simp only [List.length_map, hDl, Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      symm
      refine putArgs_get (n := g.stack + g.argBytes) (hBd _ hstk) ?_ hj
      intro w hw h4
      have h1 := place_key _ _ _ _ w hw
      have h2 := he.args w hw
      simp only [holds, h4, ↓reduceDIte] at h2
      refine ⟨by simp only [Signature.argBytes]; omega, ?_⟩
      rw [← h2, BitVec.add_assoc, ← BitVec.ofNat_add]
    · obtain ⟨i, rfl⟩ : ∃ i, k = img.data.length + 1 + i := ⟨k - (img.data.length + 1), by omega⟩
      have hi : i < bss.length := by omega
      have e := segs_region (img := img) (g := g) (b := b) ha hi
      simp only [e] at hj ⊢
      have e2 : (D ++ putArgs g.stack (place g.params vs as 0) (.base fun j => s.mem (b + BitVec.ofNat 32 j)) :: bss.map fun bs => .base fun j => bs.getD j 0)[img.data.length + 1 + i]'(by rw [hl]; omega) =
          .base fun j => bss[i].getD j 0 := by
        rw [List.getElem_append_right (by omega)]
        have e : img.data.length + 1 + i - D.length = i + 1 := by omega
        simp only [e, List.getElem_cons_succ, List.getElem_map]
      rw [e2]
      have := he.regions (as[i], bss[i]) (by rw [← List.getElem_zip (h := by simp; omega)]; exact List.getElem_mem _) j hj
      simp only [Mm.get, Seg.at, this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have h0 : St s s.r img.entry s.f 0 s.mem = s := by
    simp only [St, ← he.pc]; rw [← he.it]
  obtain ⟨n, r', f', m', C', x', hrun, hRep', hQ⟩ := hW s.mem hRep
  simp only at hrun
  rw [h0] at hrun
  have hlen := hRep'.len; rw [segs_length ha] at hlen
  have hreg : ∀ i (hi : i < bss.length), ∀ j < bss[i].length, m' (as[i] + BitVec.ofNat 32 j) = (C'[img.data.length + 1 + i]'(by omega)).get j := by
    intro i hi j hj
    have e := segs_region (img := img) (g := g) (b := b) ha hi
    have := hRep'.seg (img.data.length + 1 + i) (by rw [segs_length ha]; omega) j (by rw [e]; exact hj)
    rwa [e] at this
  refine ⟨n, _, hrun, ?_⟩
  constructor
  · rfl
  · rfl
  · intro k hk
    obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11, h13⟩ := hQ.saved
    show r' k = s.r k
    rcases reg_cases k with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> first | assumption | (exfalso; revert hk; decide)
  · exact ⟨rfl, rfl, rfl⟩
  · exact hQ.extended
  · have e : outcome g ⟨vs, bss⟩ ⟨as, b + BitVec.ofNat 32 g.stack, ret⟩ (St { s with excl := x' } r' ret f' 0 m') =
        ⟨resR g.result r', List.zipWith (fun (m : Mm) bs => (List.range bs.length).map m.get) (C'.drop (img.data.length + 1)) bss⟩ := by
      simp only [outcome]
      congr 1
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.getElem_zipWith, List.getElem_drop]
        apply List.map_congr_left
        intro j hj
        simp only [List.length_zipWith] at h1
        exact hreg i (by omega) j (by simpa using hj)
    exact (congrArg (c.post ⟨vs, bss⟩) e).trans hQ.post
  · intro a ha'
    have hmc : ∀ x ∈ img.data.map Chunk.range ++ (b.toNat, g.stack + g.argBytes) :: writable g.params (List.zipWith (fun (a : Word) (bs : List Byte) => (a.toNat, bs.length)) as bss), ¬ Range.has x a.toNat := by
      have : mayChange img g ⟨vs, bss⟩ ⟨as, b + BitVec.ofNat 32 g.stack, ret⟩ = img.data.map Chunk.range ++ (b.toNat, g.stack + g.argBytes) :: writable g.params (List.zipWith (fun (a : Word) (bs : List Byte) => (a.toNat, bs.length)) as bss) := by
        simp only [mayChange, Layout.stack, rng hf.room h32]; rfl
      rwa [this] at ha'
    show m' a = s.mem a
    by_cases hx : ∃ r ∈ List.zipWith (fun (a : Word) (bs : List Byte) => ((a.toNat, bs.length) : Range)) as bss, Range.has r a.toNat
    · refine region_has g.params as bss (C'.drop (img.data.length + 1)) vs hf.typed ha (by simp; omega) hQ.ro ?_ (fun r hr => hmc r (by simp [hr])) hx
      intro k h1 h2 h3 j hj
      have e := segs_region (img := img) (g := g) (b := b) ha h2
      refine ⟨?_, ?_, ?_⟩
      · have := hBd _ (List.getElem_mem (show img.data.length + 1 + k < (segs img g b as bss).length by rw [segs_length ha]; omega))
        rwa [e] at this
      · simp only [List.getElem_drop]; exact hreg k h2 j hj
      · have := he.regions (as[k], bss[k]) (by rw [← List.getElem_zip (h := by simp; omega)]; exact List.getElem_mem _) j hj
        simp only [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    · apply hRep'.rest a
      intro s' hs'
      simp only [segs, List.mem_append, List.mem_cons] at hs'
      rcases hs' with hs' | rfl | hs'
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs'
        exact hmc c.range (by simp only [List.mem_append]; left; exact List.mem_map_of_mem hc)
      · exact hmc _ (by simp)
      · intro hh; apply hx
        have : (s'.1.toNat, s'.2) ∈ (List.zipWith (fun a bs => (a, bs.length)) as bss).map (fun s : Seg => ((s.1.toNat, s.2) : Range)) := List.mem_map_of_mem hs'
        rw [List.map_zipWith] at this
        exact ⟨_, this, hh⟩

/-- The claim about a function follows from one goal about symbolic states. -/
theorem meets_of {c : Contract} (h32 : g.stack < 2 ^ 32)
    (H : ∀ (vs : List (BitVec 64)) (bss : List (List Byte)) (as : List Word) (b : Word) (E : Env) (r : Reg → Word) (f : Flags)
      (fS : Nat → Byte), c.pre ⟨vs, bss⟩ = true → typed g.params vs bss = true → as.length = bss.length →
      E.Ok img (segs img g b as bss) → (b.toNat + g.stack) % 8 = 0 → 0 ∉ as →
      (∀ w ∈ place g.params vs as 0, ∀ h : w.1 < 4, r ⟨w.1, by omega⟩ = w.2) →
      r 13 = b + BitVec.ofNat 32 g.stack → r 14 = E.stop + 1 →
      WP E (segs img g b as bss) r img.entry f 0 (conts img g (place g.params vs as 0) fS bss) (Post img g c vs bss r)) :
    MeetsContract img g c := fun _ _ _ hp hf he =>
  call_of h32 (img.data.map fun c : Chunk => Mm.base c.byte) (by simp)
    (fun k h _ j hj => by simpa [Mm.get] using (entry_iff.1 he).2 _ (List.getElem_mem h) j hj) H hp hf (entry_iff.1 he).1

/-- The same with unknown contents `fD` of the image's data. -/
theorem meetsAny_of {c : Contract} (h32 : g.stack < 2 ^ 32)
    (H : ∀ (fD : Nat → Nat → Byte) (vs : List (BitVec 64)) (bss : List (List Byte)) (as : List Word) (b : Word) (E : Env) (r : Reg → Word) (f : Flags)
      (fS : Nat → Byte), c.pre ⟨vs, bss⟩ = true → typed g.params vs bss = true → as.length = bss.length →
      E.Ok img (segs img g b as bss) → (b.toNat + g.stack) % 8 = 0 → 0 ∉ as →
      (∀ w ∈ place g.params vs as 0, ∀ h : w.1 < 4, r ⟨w.1, by omega⟩ = w.2) →
      r 13 = b + BitVec.ofNat 32 g.stack → r 14 = E.stop + 1 →
      WP E (segs img g b as bss) r img.entry f 0 (contsAny img g (place g.params vs as 0) fD fS bss) (Post img g c vs bss r)) :
    MeetsContractAnyData img g c := fun _ _ s hp hf he =>
  let fD : Nat → Nat → Byte := fun k j => if h : k < img.data.length then s.mem (img.data[k].base + BitVec.ofNat 32 j) else 0
  call_of h32 (dataAny fD 0 img.data) dataAny_length
    (fun k h _ j _ => by rw [dataAny_get]; simp [fD, Mm.get, h]) (H fD) hp hf he

end CortexM.Prove
