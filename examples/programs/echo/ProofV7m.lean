import echo.CodeV7m
import echo.Spec
namespace EchoV7m
open CortexM.Machine Echo

variable {flash : Mem} {s s₀ : State} {l : Word} {p sp i : Nat} {bs o : List Byte}

abbrev cfg (flash : Mem) : Config := plainBoard .v7m flash

section
variable (h : Holds flash image)
include h

/-! ### `strlen` -/

theorem strlen_loop (hl : Link l) (hp : 0x20000000 ≤ p) (hq : p + bs.length < 0x20400000)
    (hm : Str s₀.mem p bs) : ∀ k i s, i + k = bs.length → s.pc = 0x00000564#32 → s.it = 0 →
      s.r 0 = BitVec.ofNat 32 p → s.r 1 = BitVec.ofNat 32 i → s.r 14 = l → s.r 13 = s₀.r 13 →
      (∀ j : Reg, 4 ≤ j.val → j.val ≤ 11 → s.r j = s₀.r j) → s.mem = s₀.mem →
      Reach (cfg flash) s fun t => Returned l s₀ t ∧ t.r 0 = BitVec.ofNat 32 bs.length ∧ t.mem = s₀.mem := by
  intro k
  induction k with
  | zero =>
    intro i s hi hpc hit h0 h1 h14 h13 hk hme
    have hi : i = bs.length := by omega
    subst hi
    have a := ldb (p := .v7m) (flash := flash) (a := p + bs.length) (by omega) (by omega)
    hstep (i564 h) [hpc, h0, h1, ad_add, a, hme, hm.zero]
    hstep (i566 h) [h1, ad_add]
    hstep (i568 h) []
    hstep (i56a h) [Cond.holds, subFlags]
    hstep (i56c h) []
    hstep (i56e h) [h14, hl.bx]
    refine .done ⟨⟨rfl, hit, by simp [h13], by keeps hk⟩, ?_, rfl⟩
    simp [BitVec.ofNat_add, BitVec.add_sub_cancel]
  | succ k ih =>
    intro i s hi hpc hit h0 h1 h14 h13 hk hme
    have a := ldb (p := .v7m) (flash := flash) (a := p + i) (by omega) (by omega)
    have hb := hm.bytes i (by omega)
    have hz : ¬ bs[i].setWidth 32 = 0#32 := byte_ne_zero fun e => hm.nonzero (e ▸ List.getElem_mem _)
    hstep (i564 h) [hpc, h0, h1, ad_add, a, hme, hb]
    hstep (i566 h) [h1, ad_add]
    hstep (i568 h) []
    hstep (i56a h) [Cond.holds, subFlags, hz]
    exact ih (i + 1) _ (by omega) rfl hit (by simp [h0]) (by simp [BitVec.ofNat_add]) (by simp [h14])
      (by simp [h13]) (by keeps hk) rfl

theorem strlen (hl : Link l) (hp : 0x20000000 ≤ p) (hq : p + bs.length < 0x20400000)
    (hm : Str s.mem p bs) (hpc : s.pc = 0x00000560#32) (hit : s.it = 0) (h0 : s.r 0 = BitVec.ofNat 32 p)
    (h14 : s.r 14 = l) :
    Reach (cfg flash) s fun t => Returned l s t ∧ t.r 0 = BitVec.ofNat 32 bs.length ∧ t.mem = s.mem := by
  hstep (i560 h) [hpc]
  hstep (i562 h) []
  exact strlen_loop h hl hp hq hm bs.length 0 _ (by omega) rfl hit (by simp [h0]) (by simp) (by simp [h14])
    (by simp) (by keeps fun _ _ _ => rfl) rfl

/-! ### `host_write` to standard output -/

theorem write_loop (hp : 0x20000000 ≤ p) (hq : p + bs.length < 0x20400000)
    (hdis : ∀ i < bs.length, ∀ r ∈ outRange, ¬ (r.1 ≤ p + i ∧ p + i < r.2)) :
    ∀ k i s o, i + k + 1 = bs.length → o.length + k + 1 ≤ 4096 → s.pc = 0x00000230#32 → s.it = 0 →
      s.r 1 = BitVec.ofNat 32 (p + i) → s.r 2 = BitVec.ofNat 32 (k + 1) → s.r 3 = 0x20021008#32 →
      s.r 12 = 0#32 → s.r 14 = 0x20021010#32 → Out s.mem o → Bytes s.mem p bs →
      Reach (cfg flash) s fun t => t.pc = 0x0000024e#32 ∧ t.it = 0 ∧ t.r 13 = s.r 13 ∧
        (∀ j : Reg, 5 ≤ j.val → j.val ≤ 11 → t.r j = s.r j) ∧ Out t.mem (o ++ bs.drop i) ∧
        Frame outRange s.mem t.mem := by
  intro k
  induction k with
  | zero =>
    intro i s o hi ho hpc hit h1 h2 h3 h12 h14 hout hb
    have a := ldb (p := .v7m) (flash := flash) (a := p + i) (by omega) (by omega)
    have b := stb (p := .v7m) (flash := flash) (a := 0x20021010 + o.length) (by omega) (by omega)
    have hl := hout.len
    have hs := len_shift (n := o.length) (by omega)
    have hbi := hb i (by omega)
    have hr := fun v => read_len (m := s.mem) (v := v) (n := o.length) (by omega)
    hstep (i230 h) [hpc, h3, hl]
    hstep (i232 h) [h12, hs]
    hstep (i236 h) [Cond.holds, subFlags]
    hstep (i238 h) [h1, a, hbi, ad_add]
    hstep (i23c h) [h3, hl]
    hstep (i23e h) [h2]
    hstep (i240 h) [h14, ad_add, b]
    hstep (i244 h) [h3, hr, hl]
    hstep (i246 h) [ad_add]
    hstep (i24a h) [h3]
    hstep (i24c h) [Cond.holds, subFlags]
    have hd : bs.drop i = [bs[i]] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    refine .done ⟨rfl, hit, by simp, ?_, hd ▸ hout.push (by omega), push_frame (by omega)⟩
    intro j h5 h11
    have : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 4 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h5 (by decide)
    simp [this]
  | succ k ih =>
    intro i s o hi ho hpc hit h1 h2 h3 h12 h14 hout hb
    have a := ldb (p := .v7m) (flash := flash) (a := p + i) (by omega) (by omega)
    have b := stb (p := .v7m) (flash := flash) (a := 0x20021010 + o.length) (by omega) (by omega)
    have hl := hout.len
    have hs := len_shift (n := o.length) (by omega)
    have hbi := hb i (by omega)
    have hr := fun v => read_len (m := s.mem) (v := v) (n := o.length) (by omega)
    have hz := ad_ne_zero (n := k + 1) (by omega) (by omega)
    have hz1 := ad_sub_one (k + 1)
    hstep (i230 h) [hpc, h3, hl]
    hstep (i232 h) [h12, hs]
    hstep (i236 h) [Cond.holds, subFlags]
    hstep (i238 h) [h1, a, hbi, ad_add]
    hstep (i23c h) [h3, hl]
    hstep (i23e h) [h2, hz1]
    hstep (i240 h) [h14, ad_add, b]
    hstep (i244 h) [h3, hr, hl]
    hstep (i246 h) [ad_add]
    hstep (i24a h) [h3]
    hstep (i24c h) [Cond.holds, subFlags, hz, hz1]
    have hf := push_frame (m := s.mem) (v := bs[i].setWidth 32) (w := BitVec.ofNat 32 (o.length + 1))
      (n := o.length) (by omega)
    refine Reach.seq (ih (i + 1) _ (o ++ [bs[i]]) (by omega) (by simp; omega) rfl hit
      (by simp [Nat.add_assoc]) (by simp)
      (by simp [h3]) (by simp [h12]) (by simp [h14]) (hout.push (by omega))
      (hb.frame hf (by omega) hdis)) ?_
    rintro t ⟨t1, t2, t3, t4, t5, t6⟩
    refine .done ⟨t1, t2, by simpa using t3, ?_, ?_, hf.trans t6⟩
    · intro j h5 h11
      have : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 4 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h5 (by decide)
      rw [t4 j h5 h11]; simp [this]
    · have hd : bs.drop i = bs[i] :: bs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
      rw [hd]; simpa using t5

/-- `host_write(1, p, n)` appends the bytes to the output. -/
theorem host_write (hl : Link l) (hsp : sp = 0x2000FFB8 ∨ sp = 0x2000FFD0) (hn : 0 < bs.length)
    (hp : 0x20000000 ≤ p) (hq : p + bs.length < 0x20400000) (ho : o.length + bs.length ≤ 4096)
    (hdis : ∀ i < bs.length, ∀ r ∈ touched (sp - 16) sp, ¬ (r.1 ≤ p + i ∧ p + i < r.2))
    (hpc : s.pc = 0x00000200#32) (hit : s.it = 0) (h0 : s.r 0 = 1#32) (h1 : s.r 1 = BitVec.ofNat 32 p)
    (h2 : s.r 2 = BitVec.ofNat 32 bs.length) (h13 : s.r 13 = BitVec.ofNat 32 sp) (h14 : s.r 14 = l)
    (hout : Out s.mem o) (hb : Bytes s.mem p bs) :
    Reach (cfg flash) s fun t => Returned l s t ∧ Out t.mem (o ++ bs) ∧
      Frame (touched (sp - 16) sp) s.mem t.mem := by
  have hz : ¬ BitVec.ofNat 32 bs.length = 0#32 := ad_ne_zero hn (by omega)
  obtain ⟨n, hn'⟩ : ∃ n, bs.length = n + 1 := ⟨bs.length - 1, by omega⟩
  have hd : ∀ i < bs.length, ∀ r ∈ outRange, ¬ (r.1 ≤ p + i ∧ p + i < r.2) := fun i hi r hr =>
    hdis i hi r (.tail _ hr)
  rcases hsp with rfl | rfl
  · hstep (i200 h) [hpc, h13]
    hstep (i202 h) []
    hstep (i204 h) []
    hstep (i208 h) []
    hstep (i20c h) []
    hstep (i210 h) []
    hstep (i214 h) [h0]
    hstep (i216 h) []
    hitstep (i218 h) [Cond.holds, subFlags]
    hstep (i21c h) []
    hstep (i220 h) []
    hitstep (i222 h) [Cond.holds, subFlags]
    hitstep (i226 h) [Cond.holds, subFlags]
    hstep (i22a h) [h2, hz]
    hstep (i22c h) []
    refine Reach.seq (write_loop h hp hq hd n 0 _ o (by omega) (by omega) rfl rfl (by simp [h1])
      (by simp [h2, hn']) (by simp) (by simp) (by simp) ?_ ?_) ?_
    · refine hout.frame (R := [(0x2000ffa8, 0x2000ffb8)]) ?_ (by omega) (by simp)
      frames
    · refine hb.frame (R := [(0x2000ffa8, 0x2000ffb8)]) ?_ (by omega) fun i hi r hr => hdis i hi r (by simp at hr; simp [touched, hr])
      frames
    rintro t ⟨t1, t2, t3, t4, t5, t6⟩
    have w0 := t6.word (p := BitVec.ofNat 32 (0x2000ffa8)) (by decide)
    have w1 := t6.word (p := BitVec.ofNat 32 (0x2000ffac)) (by decide)
    have w2 := t6.word (p := BitVec.ofNat 32 (0x2000ffb0)) (by decide)
    have w3 := t6.word (p := BitVec.ofNat 32 (0x2000ffb4)) (by decide)
    simp (disch := decide) [read_write_disj, Size.trunc] at t3 w0 w1 w2 w3
    hstep (i24e h) [t1, t3, w0, w1, w2, w3, hl.bx, h14]
    refine .done ⟨⟨rfl, t2, by simp [h13], ?_⟩, by simpa using t5, ?_⟩
    · have k5 := t4 5 (by decide) (by decide); have k8 := t4 8 (by decide) (by decide)
      have k9 := t4 9 (by decide) (by decide); have k10 := t4 10 (by decide) (by decide)
      have k11 := t4 11 (by decide) (by decide)
      simp at k5 k8 k9 k10 k11
      exact keep_of (by simp) (by simp [k5]) (by simp) (by simp) (by simp [k8]) (by simp [k9])
        (by simp [k10]) (by simp [k11])
    · refine Frame.trans (Frame.stack (lo := 0x2000ffa8) (sp := 0x2000ffb8) ?_) (t6.mono fun _ => .inr)
      frames
  · hstep (i200 h) [hpc, h13]
    hstep (i202 h) []
    hstep (i204 h) []
    hstep (i208 h) []
    hstep (i20c h) []
    hstep (i210 h) []
    hstep (i214 h) [h0]
    hstep (i216 h) []
    hitstep (i218 h) [Cond.holds, subFlags]
    hstep (i21c h) []
    hstep (i220 h) []
    hitstep (i222 h) [Cond.holds, subFlags]
    hitstep (i226 h) [Cond.holds, subFlags]
    hstep (i22a h) [h2, hz]
    hstep (i22c h) []
    refine Reach.seq (write_loop h hp hq hd n 0 _ o (by omega) (by omega) rfl rfl (by simp [h1])
      (by simp [h2, hn']) (by simp) (by simp) (by simp) ?_ ?_) ?_
    · refine hout.frame (R := [(0x2000ffc0, 0x2000ffd0)]) ?_ (by omega) (by simp)
      frames
    · refine hb.frame (R := [(0x2000ffc0, 0x2000ffd0)]) ?_ (by omega) fun i hi r hr => hdis i hi r (by simp at hr; simp [touched, hr])
      frames
    rintro t ⟨t1, t2, t3, t4, t5, t6⟩
    have w0 := t6.word (p := BitVec.ofNat 32 (0x2000ffc0)) (by decide)
    have w1 := t6.word (p := BitVec.ofNat 32 (0x2000ffc4)) (by decide)
    have w2 := t6.word (p := BitVec.ofNat 32 (0x2000ffc8)) (by decide)
    have w3 := t6.word (p := BitVec.ofNat 32 (0x2000ffcc)) (by decide)
    simp (disch := decide) [read_write_disj, Size.trunc] at t3 w0 w1 w2 w3
    hstep (i24e h) [t1, t3, w0, w1, w2, w3, hl.bx, h14]
    refine .done ⟨⟨rfl, t2, by simp [h13], ?_⟩, by simpa using t5, ?_⟩
    · have k5 := t4 5 (by decide) (by decide); have k8 := t4 8 (by decide) (by decide)
      have k9 := t4 9 (by decide) (by decide); have k10 := t4 10 (by decide) (by decide)
      have k11 := t4 11 (by decide) (by decide)
      simp at k5 k8 k9 k10 k11
      exact keep_of (by simp) (by simp [k5]) (by simp) (by simp) (by simp [k8]) (by simp [k9])
        (by simp [k10]) (by simp [k11])
    · refine Frame.trans (Frame.stack (lo := 0x2000ffc0) (sp := 0x2000ffd0) ?_) (t6.mono fun _ => .inr)
      frames

/-! ### `fputc`, `putchar`, `fputs` -/

/-- `stdout` is open on descriptor 1. -/
def Stdout (m : Mem) : Prop := m.read .w 0x20000000#32 = 1#32

theorem fputc {b : Byte} (hl : Link l) (hpc : s.pc = 0x000002f6#32) (hit : s.it = 0)
    (h0 : s.r 0 = b.setWidth 32) (h1 : s.r 1 = 0x20000000#32) (h13 : s.r 13 = 0x2000FFC8#32) (h14 : s.r 14 = l)
    (ho : o.length + 1 ≤ 4096) (hs : Stdout s.mem) (hout : Out s.mem o) :
    Reach (cfg flash) s fun t => Returned l s t ∧ Out t.mem (o ++ [b]) ∧
      Frame (touched 0x2000FF00 0x2000FFC8) s.mem t.mem := by
  unfold Stdout at hs
  hstep (i2f6 h) [hpc, h13]
  hstep (i2f8 h) []
  hstep (i2fa h) []
  hstep (i2fc h) [h1, hs]
  hstep (i2fe h) [h0]
  hstep (i302 h) []
  hstep (i304 h) []
  hstep (i306 h) []
  hstep (i308 h) []
  refine Reach.seq (host_write h (l := 0x30d#32) (sp := 0x2000FFB8) (p := 0x2000FFBF) (bs := [b]) (o := o)
    (by decide) (.inl rfl) (by simp) (by decide) (by simp) (by simpa using ho) (by simp [touched, outRange]) rfl hit
    (by simp) (by simp) (by simp) (by simp) (by simp) ?_ ?_) ?_
  · refine hout.frame (R := [(0x2000FF00, 0x2000FFC8)]) ?_ (by omega) (by simp)
    frames
  · exact Bytes.single (by decide)
  rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
  have w0 := t6.word (p := 0x2000FFC0#32) (by decide)
  have w1 := t6.word (p := 0x2000FFC4#32) (by decide)
  obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
  simp (disch := decide) [read_write_disj, Size.trunc] at t1 t3 w0 w1 k4 k5 k6 k7 k8 k9 k10 k11
  hstep (i30c h) [t1, k7]
  hstep (i310 h) [t3]
  hstep (i312 h) [w0, w1, h14, hl.bx]
  refine .done ⟨⟨rfl, t2, by simp [h13], ?_⟩, t5, ?_⟩
  · exact keep_of (by simp [k4]) (by simp [k5]) (by simp [k6]) (by simp) (by simp [k8]) (by simp [k9])
      (by simp [k10]) (by simp [k11])
  · refine Frame.trans (Frame.stack (lo := 0x2000FF00) (sp := 0x2000FFC8) ?_) (t6.grow (by decide) (by decide))
    frames

end
end EchoV7m
