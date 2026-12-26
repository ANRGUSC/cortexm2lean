import CortexM.Machine.Aapcs
/-!
`entryState` meets `Entry` whenever the addresses fit. So for every input of a `Callable` function
there is a state to which its `MeetsContract` applies.
-/
namespace CortexM.Machine
open CC2Lean

/-! ### Addresses as numbers -/

theorem sub_lt_iff {x a : Word} {n : Nat} (h : a.toNat + n < 2 ^ 32) :
    (x - a).toNat < n ↔ a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  rw [BitVec.toNat_sub]; have := x.isLt; have := a.isLt; omega

theorem add_ofNat_toNat {a : Word} {j n : Nat} (h : a.toNat + n < 2 ^ 32) (hj : j < n) :
    (a + BitVec.ofNat 32 j).toNat = a.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := a.isLt; omega

theorem add_ofNat_sub {a : Word} {j : Nat} (hj : j < 2 ^ 32) :
    (a + BitVec.ofNat 32 j - a).toNat = j := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; have := a.isLt; omega

/-! ### Slots -/

theorem place_key (ps vs as k) : ∀ w ∈ place ps vs as k, k ≤ w.1 ∧ w.1 < slots ps k := by
  have mono : ∀ ps k, k ≤ slots ps k := by
    intro ps k
    fun_induction slots ps k <;> omega
  fun_induction place ps vs as k with
  | case1 sg ps' v vs as k ih =>
    intro w hw
    simp only [List.mem_cons] at hw; simp only [slots]
    have := mono ps' (k + k % 2 + 2)
    rcases hw with rfl | rfl | hw
    · simp only; omega
    · simp only; omega
    · have := ih w hw; omega
  | case2 n sg ps' v vs as k hn ih =>
    intro w hw
    have e : slots (.int n sg :: ps') k = slots ps' (k + 1) := by
      rw [slots]; intro _ h; injection h with h _; exact hn h
    simp only [List.mem_cons] at hw; rw [e]
    have := mono ps' (k + 1)
    rcases hw with rfl | hw
    · simp only; omega
    · have := ih w hw; omega
  | case3 b ps' vs a as k ih =>
    intro w hw
    have e : slots (.region b :: ps') k = slots ps' (k + 1) := by simp [slots]
    simp only [List.mem_cons] at hw; rw [e]
    have := mono ps' (k + 1)
    rcases hw with rfl | hw
    · simp only; omega
    · have := ih w hw; omega
  | case4 => intro w hw; cases hw

theorem place_nodup (ps vs as k) : (place ps vs as k).Pairwise fun a b => a.1 < b.1 := by
  fun_induction place ps vs as k with
  | case1 sg ps' v vs as k ih =>
    refine .cons ?_ (.cons ?_ ih)
    · intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · simp
      · have := (place_key _ _ _ _ w hw).1; simp only; omega
    · intro w hw; have := (place_key _ _ _ _ w hw).1; simp only; omega
  | case2 n sg ps' v vs as k hn ih =>
    refine .cons ?_ ih; intro w hw; have := (place_key _ _ _ _ w hw).1; simp only; omega
  | case3 b ps' vs a as k ih =>
    refine .cons ?_ ih; intro w hw; have := (place_key _ _ _ _ w hw).1; simp only; omega
  | case4 => exact .nil

theorem putRegs_high (ws r) (k : Reg) (hk : 4 ≤ k.val) : putRegs ws r k = r k := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [putRegs, List.foldr_cons]
    split
    · rw [upd_ne]; · exact ih
      intro e; rw [e] at hk; simp only at hk; omega
    · exact ih

theorem putRegs_slot (ws r) (hp : ws.Pairwise fun a b => a.1 < b.1) (w) (hw : w ∈ ws) (h : w.1 < 4) :
    putRegs ws r ⟨w.1, by omega⟩ = w.2 := by
  induction ws with
  | nil => cases hw
  | cons u ws ih =>
    cases hp with
    | cons h1 h2 =>
      simp only [putRegs, List.foldr_cons]
      cases hw with
      | head => simp [h]
      | tail _ hw =>
        have := h1 w hw
        split
        · rw [upd_ne]; · exact ih h2 hw
          intro e; injection e with e; omega
        · exact ih h2 hw

/-! ### Stack arguments -/

theorem putStack_frame (sp : Word) (ws m) (n : Nat) (hn : ∀ w ∈ ws, w.1 < 4 + n)
    (hb : sp.toNat + 4 * n < 2 ^ 32) (x : Word) (hx : ¬ (sp.toNat ≤ x.toNat ∧ x.toNat < sp.toNat + 4 * n)) :
    putStack sp ws m x = m x := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [putStack, List.foldr_cons]
    have ih := ih fun w hw => hn w (.tail _ hw)
    split
    · exact ih
    · rw [write_frame]; · exact ih
      have := hn w (.head _)
      simp only [Size.bytes]
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; have := x.isLt; have := sp.isLt; omega

theorem putStack_slot (sp : Word) (ws m) (n : Nat) (hn : ∀ w ∈ ws, w.1 < 4 + n)
    (hb : sp.toNat + 4 * n < 2 ^ 32) (hp : ws.Pairwise fun a b => a.1 < b.1) (w) (hw : w ∈ ws) (h : ¬ w.1 < 4) :
    (putStack sp ws m).read .w (sp + BitVec.ofNat 32 (4 * (w.1 - 4))) = w.2 := by
  induction ws with
  | nil => cases hw
  | cons u ws ih =>
    cases hp with
    | cons h1 h2 =>
      simp only [putStack, List.foldr_cons]
      cases hw with
      | head => simp [h, Size.trunc]
      | tail _ hw =>
        have h3 := h1 w hw
        have ih := ih (fun w hw => hn w (.tail _ hw)) h2 hw
        split
        · exact ih
        · rw [read_write_disj]; · exact ih
          have h4 := hn w (.tail _ hw)
          have := sp.isLt
          apply Disj.of_nat <;> simp only [Size.bytes, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

/-! ### Regions and image data -/

theorem putRegions_frame (xs : List (Word × List Byte)) (m) (hb : ∀ x ∈ xs, x.1.toNat + x.2.length < 2 ^ 32) (a : Word)
    (h : ∀ x ∈ xs, ¬ Range.has (x.1.toNat, x.2.length) a.toNat) :
    xs.foldr (fun x m => putBytes x.1 x.2 m) m a = m a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, putBytes]
    rw [dite_eq_right]
    · exact ih (fun x hx => hb x (.tail _ hx)) fun x hx => h x (.tail _ hx)
    · rw [sub_lt_iff (hb x (.head _))]; exact h x (.head _)

theorem putRegions_get (xs : List (Word × List Byte)) (m) (hb : ∀ x ∈ xs, x.1.toNat + x.2.length < 2 ^ 32)
    (hp : xs.Pairwise fun x y => Range.apart (x.1.toNat, x.2.length) (y.1.toNat, y.2.length)) :
    ∀ x ∈ xs, bytesAt (xs.foldr (fun x m => putBytes x.1 x.2 m) m) x.1 x.2 := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx j hj
    simp only [List.foldr_cons, putBytes]
    have hbx := hb x hx
    have hx32 : j < 2 ^ 32 := by omega
    cases hp with
    | cons h1 h2 =>
      cases hx with
      | head =>
        rw [dite_eq_left (by rw [add_ofNat_sub hx32]; exact hj)]
        simp only [add_ofNat_sub hx32]
      | tail _ hx =>
        rw [dite_eq_right]
        · exact ih (fun x hx => hb x (.tail _ hx)) h2 x hx j hj
        · rw [sub_lt_iff (hb y (.head _)), add_ofNat_toNat hbx hj]
          have := h1 x hx; simp only [Range.apart] at this; omega

theorem chunkMem_get (cs : List Chunk) (m) (hb : ∀ c ∈ cs, c.base.toNat + c.size < 2 ^ 32)
    (hp : cs.Pairwise fun c d => c.range.apart d.range) :
    ∀ c ∈ cs, ∀ j < c.size, chunkMem cs m (c.base + BitVec.ofNat 32 j) = c.byte j := by
  induction cs with
  | nil => intro c hc; cases hc
  | cons d ds ih =>
    intro c hc j hj
    have e := add_ofNat_toNat (hb c hc) hj
    simp only [chunkMem, e]
    cases hp with
    | cons h1 h2 =>
      cases hc with
      | head =>
        rw [ite_eq_left (by omega)]; congr 1; omega
      | tail _ hc =>
        rw [ite_eq_right]
        · exact ih (fun c hc => hb c (.tail _ hc)) h2 c hc j hj
        · have := h1 c hc; simp only [Range.apart, Chunk.range] at this; omega

/-! ### The entry state -/

theorem entryState_entry {img g i l} (h : Fits img g i l) (r f m) :
    Entry img g i l (entryState img g i l r f m) := by
  have hz : ∀ (as : List Word) (rs : List (List Byte)),
      List.zipWith (fun a bs => (a.toNat, bs.length)) as rs = (as.zip rs).map fun x => (x.1.toNat, x.2.length) := by
    intro as rs; simp [List.zip, List.map_zipWith]
  have hr : l.regions i = (l.addrs.zip i.regions).map fun x => (x.1.toNat, x.2.length) := hz _ _
  have hb := h.bounded
  have hp := h.apart
  simp only [ranges, hr, List.pairwise_append, List.pairwise_cons, List.pairwise_map] at hp
  obtain ⟨⟨-, hdd, -⟩, ⟨hsr, hrr⟩, hcs⟩ := hp
  have hbr : ∀ x ∈ l.addrs.zip i.regions, x.1.toNat + x.2.length < 2 ^ 32 := fun x hx =>
    hb (x.1.toNat, x.2.length) (by simp only [ranges, hr, List.mem_append, List.mem_cons, List.mem_map]; exact .inr (.inr ⟨x, hx, rfl⟩))
  have hbd : ∀ c ∈ img.data, c.base.toNat + c.size < 2 ^ 32 := fun c hc =>
    hb c.range (by simp only [ranges, List.mem_append, List.mem_map]; exact .inl (.inr ⟨c, hc, rfl⟩))
  have hbs : l.sp.toNat + 4 * (slots g.params 0 - 4) < 2 ^ 32 := by
    have := hb (l.stack g) (by simp [ranges])
    have := h.room; simp only [Layout.stack, Signature.argBytes] at *; omega
  have hn : ∀ w ∈ place g.params i.scalars l.addrs 0, w.1 < 4 + (slots g.params 0 - 4) := fun w hw => by
    have := (place_key _ _ _ _ w hw).2; omega
  have hq := place_nodup g.params i.scalars l.addrs 0
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, putRegions_get _ _ hbr hrr, ?_⟩
  · simp only [entryState]; rw [putRegs_high _ _ _ (by decide), upd_ne _ _ (by decide), upd_same]
  · simp only [entryState]; rw [putRegs_high _ _ _ (by decide), upd_same]
  · intro w hw
    unfold holds
    split
    · rename_i h4; exact putRegs_slot _ _ hq w hw h4
    · rename_i h4
      refine Eq.trans (read_congr fun j hj => ?_) (putStack_slot l.sp _ (chunkMem img.data m) _ hn hbs hq w hw h4)
      apply putRegions_frame _ _ hbr
      intro x hx
      have h1 := hsr _ (List.mem_map_of_mem (f := fun x : Word × List Byte => (x.1.toNat, x.2.length)) hx)
      have h2 := hn w hw
      have := l.sp.isLt
      have := h.room
      simp only [Size.bytes] at hj
      simp only [Range.has, Range.apart, Layout.stack, Signature.argBytes, BitVec.toNat_add, BitVec.toNat_ofNat] at *
      omega
  · intro c hc j hj
    have e := add_ofNat_toNat (hbd c hc) hj
    have h1 := hcs c.range (List.mem_append_right _ (List.mem_map_of_mem hc))
    refine Eq.trans (putRegions_frame _ _ hbr _ ?_) (Eq.trans (putStack_frame l.sp _ _ _ hn hbs _ ?_)
      (chunkMem_get _ _ hbd hdd c hc j hj))
    · intro x hx
      have := h1 (x.1.toNat, x.2.length) (.tail _ (List.mem_map_of_mem (f := fun x : Word × List Byte => (x.1.toNat, x.2.length)) hx))
      simp only [Range.has, Range.apart, Chunk.range, e] at *; omega
    · have := h1 _ (.head _)
      have := h.room
      simp only [Range.apart, Chunk.range, Layout.stack, Signature.argBytes, e] at *; omega

/-- A callable function has an intended input with an entry state. -/
theorem Callable.entry {img g c} (h : Callable img g c) :
    ∃ i l s, c.pre i = true ∧ Fits img g i l ∧ Entry img g i l s := by
  obtain ⟨i, l, hc, hf⟩ := h
  exact ⟨i, l, _, hc, hf, entryState_entry hf (fun _ => 0) {} (fun _ => 0)⟩

end CortexM.Machine
