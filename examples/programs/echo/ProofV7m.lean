import echo.CodeV7m
import echo.Spec
/-! `echo`, ARMv7-M image: the contracts of its functions, `main`, and the program from reset. -/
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

theorem putchar {b : Byte} (hl : Link l) (hpc : s.pc = 0x00000314#32) (hit : s.it = 0)
    (h0 : s.r 0 = b.setWidth 32) (h13 : s.r 13 = 0x2000FFE0#32) (h14 : s.r 14 = l)
    (ho : o.length + 1 ≤ 4096) (hs : Stdout s.mem) (hout : Out s.mem o) :
    Reach (cfg flash) s fun t => Returned l s t ∧ Out t.mem (o ++ [b]) ∧
      Frame (touched 0x2000FF00 0x2000FFE0) s.mem t.mem := by
  unfold Stdout at hs
  hstep (i314 h) [hpc, h13]
  hstep (i316 h) []
  hstep (i318 h) []
  hstep (i31a h) []
  hstep (i31e h) []
  hstep (i322 h) [hs]
  hstep (i324 h) [h0]
  hstep (i328 h) []
  hstep (i32a h) []
  hstep (i32c h) []
  hstep (i32e h) []
  refine Reach.seq (host_write h (l := 0x333#32) (sp := 0x2000FFD0) (p := 0x2000FFD7) (bs := [b]) (o := o)
    (by decide) (.inr rfl) (by simp) (by decide) (by simp) (by simpa using ho) (by simp [touched, outRange]) rfl hit
    (by simp) (by simp) (by simp) (by simp) (by simp) ?_ ?_) ?_
  · refine hout.frame (R := [(0x2000FF00, 0x2000FFE0)]) ?_ (by omega) (by simp)
    frames
  · exact Bytes.single (by decide)
  rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
  have w0 := t6.word (p := 0x2000FFD8#32) (by decide)
  have w1 := t6.word (p := 0x2000FFDC#32) (by decide)
  obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
  simp (disch := decide) [read_write_disj, Size.trunc] at t1 t3 w0 w1 k4 k5 k6 k7 k8 k9 k10 k11
  hstep (i332 h) [t1, k7]
  hstep (i336 h) [t3]
  hstep (i338 h) [w0, w1, h14, hl.bx]
  refine .done ⟨⟨rfl, t2, by simp [h13], ?_⟩, t5, ?_⟩
  · exact keep_of (by simp [k4]) (by simp [k5]) (by simp [k6]) (by simp) (by simp [k8]) (by simp [k9])
      (by simp [k10]) (by simp [k11])
  · refine Frame.trans (Frame.stack (lo := 0x2000FF00) (sp := 0x2000FFE0) ?_) (t6.grow (by decide) (by decide))
    frames

/-- `fputs(p, stdout)` -/
theorem fputs (hl : Link l) (hpc : s.pc = 0x0000033a#32) (hit : s.it = 0)
    (h0 : s.r 0 = BitVec.ofNat 32 p) (h1 : s.r 1 = 0x20000000#32) (h13 : s.r 13 = 0x2000FFC8#32) (h14 : s.r 14 = l)
    (hp : 0x20020008 ≤ p) (hq : p + bs.length < 0x20021000) (hb : Str s.mem p bs)
    (ho : o.length + bs.length ≤ 4096) (hs : Stdout s.mem) (hout : Out s.mem o) :
    Reach (cfg flash) s fun t => Returned l s t ∧ Out t.mem (o ++ bs) ∧
      Frame (touched 0x2000FF00 0x2000FFC8) s.mem t.mem := by
  unfold Stdout at hs
  have hdis : ∀ i ≤ bs.length, ∀ r ∈ touched 0x2000FF00 0x2000FFC8, ¬ (r.1 ≤ p + i ∧ p + i < r.2) := by
    intro i hi; simp [touched, outRange]; omega
  hstep (i33a h) [hpc, h13]
  hstep (i33c h) []
  hstep (i33e h) []
  hstep (i340 h) []
  hstep (i342 h) []
  refine Reach.seq (strlen h (l := 0x347#32) (p := p) (bs := bs) (by decide) (by omega) (by omega)
    (hb.frame (R := touched 0x2000FF00 0x2000FFC8) ?_ (by omega) hdis) rfl hit (by simp [h0]) (by simp)) ?_
  · refine Frame.stack ?_
    frames
  rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
  obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
  simp [h0, h1] at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
  have hf1 : Frame [(0x2000FF00, 0x2000FFC8)] s.mem t.mem := by
    rw [t6]
    frames
  have hf0 := hf1.stack
  have w0 : t.mem.read .w 0x2000FFB8#32 = s.r 4 := by rw [t6]; simp (disch := decide) [read_write_disj, Size.trunc]
  have w1 : t.mem.read .w 0x2000FFBC#32 = s.r 5 := by rw [t6]; simp (disch := decide) [read_write_disj, Size.trunc]
  have w2 : t.mem.read .w 0x2000FFC0#32 = s.r 7 := by rw [t6]; simp (disch := decide) [read_write_disj, Size.trunc]
  have w3 : t.mem.read .w 0x2000FFC4#32 = s.r 14 := by rw [t6]; simp (disch := decide) [read_write_disj, Size.trunc]
  have hs' : t.mem.read .w 0x20000000#32 = 1#32 := (hf0.word (by decide)).trans hs
  rcases Nat.eq_zero_or_pos bs.length with hz | hz
  · have hbs : bs = [] := List.length_eq_zero_iff.mp hz
    subst hbs
    hstep (i346 h) [t1, t5]
    hstep (i352 h) []
    hstep (i354 h) [t3, w0, w1, w2, w3, h14, hl.bx]
    refine .done ⟨⟨rfl, t2, by simp [h13], ?_⟩, ?_, hf0⟩
    · exact keep_of (by simp) (by simp) (by simp [k6]) (by simp) (by simp [k8]) (by simp [k9])
        (by simp [k10]) (by simp [k11])
    · simpa using hout.frame hf1 (by omega) (by simp)
  · have hz' : ¬ BitVec.ofNat 32 bs.length = 0#32 := ad_ne_zero hz (by omega)
    hstep (i346 h) [t1, t5, hz']
    hstep (i348 h) [t5]
    hstep (i34a h) [k5, hs']
    hstep (i34c h) [k4]
    hstep (i34e h) []
    refine Reach.seq (host_write h (l := 0x353#32) (sp := 0x2000FFB8) (p := p) (bs := bs) (o := o)
      (by decide) (.inl rfl) hz (by omega) (by omega) ho ?_ rfl t2
      (by simp) (by simp) (by simp) (by simp [t3]) (by simp)
      (hout.frame hf1 (by omega) (by simp)) (hb.bytes.frame hf0 (by omega) fun i hi => hdis i (by omega))) ?_
    · intro i hi; simp [touched, outRange]; omega
    rintro u ⟨⟨u1, u2, u3, u4⟩, u5, u6⟩
    obtain ⟨j4, j5, j6, j7, j8, j9, j10, j11⟩ := each u4
    simp [k4, k5, k6, k7, k8, k9, k10, k11, t3] at u1 u3 j4 j5 j6 j7 j8 j9 j10 j11
    have v0 := (u6.word (p := 0x2000FFB8#32) (by decide)).trans w0
    have v1 := (u6.word (p := 0x2000FFBC#32) (by decide)).trans w1
    have v2 := (u6.word (p := 0x2000FFC0#32) (by decide)).trans w2
    have v3 := (u6.word (p := 0x2000FFC4#32) (by decide)).trans w3
    hstep (i352 h) [u1]
    hstep (i354 h) [u3, v0, v1, v2, v3, h14, hl.bx]
    refine .done ⟨⟨rfl, u2, by simp [h13], ?_⟩, u5, hf0.trans (u6.grow (by decide) (by decide))⟩
    exact keep_of (by simp) (by simp) (by simp [j6]) (by simp) (by simp [j8]) (by simp [j9])
      (by simp [j10]) (by simp [j11])

/-- `putword(stdout, p)` writes a space unless it is the first word, and the word. -/
theorem putword {first : Bool} (hl : Link l) (hpc : s.pc = 0x000001c8#32) (hit : s.it = 0)
    (h0 : s.r 0 = 0x20000000#32) (h1 : s.r 1 = BitVec.ofNat 32 p) (h13 : s.r 13 = 0x2000FFE0#32) (h14 : s.r 14 = l)
    (hp : 0x20020008 ≤ p) (hq : p + bs.length < 0x20021000) (hb : Str s.mem p bs)
    (hfl : s.mem.read .b 0x2000002C#32 = if first then 0#32 else 1#32)
    (ho : o.length + bs.length + 1 ≤ 4096) (hs : Stdout s.mem) (hout : Out s.mem o) :
    Reach (cfg flash) s fun t => Returned l s t ∧ Out t.mem (o ++ (if first then [] else [32#8]) ++ bs) ∧
      t.mem.read .b 0x2000002C#32 = 1#32 ∧ Frame (wordRange 0x2000FFE0) s.mem t.mem := by
  have hdis : ∀ i ≤ bs.length, ∀ r ∈ touched 0x2000FF00 0x2000FFE0, ¬ (r.1 ≤ p + i ∧ p + i < r.2) := by
    intro i hi; simp [touched, outRange]; omega
  -- the second half, from the call of fputs on
  have rest : ∀ (u : State) (o : List Byte), u.pc = 0x000001ea#32 → u.it = 0 → u.r 4 = BitVec.ofNat 32 p →
      u.r 5 = 0x20000000#32 → u.r 6 = 0x2000002C#32 → u.r 13 = 0x2000FFC8#32 →
      (∀ j : Reg, 8 ≤ j.val → j.val ≤ 10 → u.r j = s.r j) →
      u.mem.read .w 0x2000FFC8#32 = s.r 11 → u.mem.read .w 0x2000FFCC#32 = s.r 4 → u.mem.read .w 0x2000FFD0#32 = s.r 5 →
      u.mem.read .w 0x2000FFD4#32 = s.r 6 → u.mem.read .w 0x2000FFD8#32 = s.r 7 → u.mem.read .w 0x2000FFDC#32 = l →
      o.length + bs.length ≤ 4096 → Out u.mem o → Frame (touched 0x2000FF00 0x2000FFE0) s.mem u.mem →
      Reach (cfg flash) u fun t => Returned l s t ∧ Out t.mem (o ++ bs) ∧
        t.mem.read .b 0x2000002C#32 = 1#32 ∧ Frame (wordRange 0x2000FFE0) s.mem t.mem := by
    intro u o upc uit u4 u5 u6 u13 uk w0 w1 w2 w3 w4 w5 ho uout uf
    hstep (i1ea h) [upc, u4]
    hstep (i1ec h) [u5]
    hstep (i1ee h) []
    refine Reach.seq (fputs h (l := 0x1f3#32) (p := p) (bs := bs) (o := o) (by decide) rfl uit (by simp) (by simp)
      (by simp [u13]) (by simp) hp hq (hb.frame uf (by omega) hdis) ho ((uf.word (by decide)).trans hs) uout) ?_
    rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
    obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
    have e8 := uk 8 (by decide) (by decide); have e9 := uk 9 (by decide) (by decide)
    have e10 := uk 10 (by decide) (by decide)
    simp [u4, u5, u6, u13, e8, e9, e10] at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
    have v0 := (t6.word (p := 0x2000FFC8#32) (by decide)).trans w0
    have v1 := (t6.word (p := 0x2000FFCC#32) (by decide)).trans w1
    have v2 := (t6.word (p := 0x2000FFD0#32) (by decide)).trans w2
    have v3 := (t6.word (p := 0x2000FFD4#32) (by decide)).trans w3
    have v4 := (t6.word (p := 0x2000FFD8#32) (by decide)).trans w4
    have v5 := (t6.word (p := 0x2000FFDC#32) (by decide)).trans w5
    hstep (i1f2 h) [t1]
    hstep (i1f4 h) [k6]
    hstep (i1f6 h) [t3, v0]
    hstep (i1fa h) [v1, v2, v3, v4, v5, hl.bx]
    have hfr : Frame [(0x2000002C, 0x2000002D)] t.mem (Mem.write t.mem .b 0x2000002c#32 1#32) := by frames
    refine .done ⟨⟨rfl, t2, by simp [h13], ?_⟩, ?_, by simp [Size.trunc], ?_⟩
    · exact keep_of (by simp) (by simp) (by simp) (by simp) (by simp [k8]) (by simp [k9])
        (by simp [k10]) (by simp)
    · exact t5.frame hfr (by simpa using ho) (by simp)
    · exact ((toWord uf (by decide)).trans (toWord t6 (by decide))).trans (hfr.mono fun _ => Or.imp id False.elim)
  have prologue : Reach (cfg flash) s fun u => u.pc = 0x000001e0#32 ∧ u.it = 0 ∧ u.r 4 = BitVec.ofNat 32 p ∧
      u.r 5 = 0x20000000#32 ∧ u.r 6 = 0x2000002C#32 ∧ u.r 13 = 0x2000FFC8#32 ∧
      (∀ j : Reg, 8 ≤ j.val → j.val ≤ 10 → u.r j = s.r j) ∧
      u.mem.read .w 0x2000FFC8#32 = s.r 11 ∧ u.mem.read .w 0x2000FFCC#32 = s.r 4 ∧ u.mem.read .w 0x2000FFD0#32 = s.r 5 ∧
      u.mem.read .w 0x2000FFD4#32 = s.r 6 ∧ u.mem.read .w 0x2000FFD8#32 = s.r 7 ∧ u.mem.read .w 0x2000FFDC#32 = l ∧
      u.f.z = !first ∧ Frame [(0x2000FF00, 0x2000FFE0)] s.mem u.mem := by
    hstep (i1c8 h) [hpc, h13]
    hstep (i1ca h) []
    hstep (i1cc h) []
    hstep (i1d0 h) []
    hstep (i1d4 h) []
    hstep (i1d8 h) [hfl]
    hstep (i1da h) [h1]
    hstep (i1dc h) []
    hstep (i1de h) [h0]
    refine .done ⟨rfl, hit, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j a b
      have : j = 8 ∨ j = 9 ∨ j = 10 := by
        rcases j with ⟨j, hj⟩; simp only [Fin.ext_iff] at *; omega
      rcases this with rfl | rfl | rfl <;> simp
    · simp [Size.trunc]
    · simp (disch := decide) [read_write_disj, Size.trunc]
    · simp (disch := decide) [read_write_disj, Size.trunc]
    · simp (disch := decide) [read_write_disj, Size.trunc]
    · simp (disch := decide) [read_write_disj, Size.trunc]
    · simp (disch := decide) [read_write_disj, Size.trunc, h14]
    · cases first <;> simp [subFlags]
    · frames
  refine Reach.seq prologue ?_
  rintro u ⟨u1, u2, u4, u5, u6, u13, uk, w0, w1, w2, w3, w4, w5, uz, uf⟩
  have uout := hout.frame uf (by omega) (by simp)
  cases first with
  | true =>
    hstep (i1e0 h) [u1, Cond.holds, uz]
    refine rest _ o ?_ u2 u4 u5 u6 u13 uk w0 w1 w2 w3 w4 w5 (by omega) uout uf.stack
    rfl
  | false =>
    hstep (i1e0 h) [u1, Cond.holds, uz]
    hstep (i1e2 h) []
    hstep (i1e4 h) [u5]
    hstep (i1e6 h) []
    refine Reach.seq (fputc h (l := 0x1eb#32) (b := 32#8) (o := o) (by decide) rfl u2 (by simp) (by simp)
      (by simp [u13]) (by simp) (by omega) ((uf.word (by decide)).trans hs) uout) ?_
    rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
    obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
    simp [u4, u5, u6, u13] at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
    have r := rest t (o ++ [32#8]) t1 t2 k4 k5 k6 t3 ?_
      ((t6.word (by decide)).trans w0) ((t6.word (by decide)).trans w1) ((t6.word (by decide)).trans w2)
      ((t6.word (by decide)).trans w3) ((t6.word (by decide)).trans w4) ((t6.word (by decide)).trans w5)
      (by simp; omega) t5 (uf.stack.trans (t6.grow (by decide) (by decide)))
    · simpa using r
    · intro j a b
      rw [← uk j a b]
      have := t4 j (by omega) (by omega)
      have h0 : j ≠ 0 := by rintro rfl; exact absurd a (by decide)
      have h1 : j ≠ 1 := by rintro rfl; exact absurd a (by decide)
      have h14 : j ≠ 14 := by rintro rfl; exact absurd b (by decide)
      simpa [h0, h1, h14] using this

/-! ### `strcmp` with "-n", and closing -/

omit h in
theorem sub_eq {a b : Word} (h : a - b = 0#32) : a = b := by
  have := congrArg (· + b) h
  simpa [BitVec.sub_add_cancel] using this

/-- `strcmp(p, "-n")` is 0 exactly for that string. -/
theorem strcmp_n (hl : Link l) (hpc : s.pc = 0x00000570#32) (hit : s.it = 0)
    (h0 : s.r 0 = BitVec.ofNat 32 p) (h1 : s.r 1 = 0x5f3#32) (h14 : s.r 14 = l)
    (hp : 0x20000000 ≤ p) (hq : p + bs.length < 0x20400000) (hb : Str s.mem p bs) :
    Reach (cfg flash) s fun t => Returned l s t ∧ (t.r 0 = 0#32 ↔ bs = [45#8, 110#8]) ∧ t.mem = s.mem := by
  suffices H : ∀ D : Prop, (bs = [45#8, 110#8] ↔ D) →
      Reach (cfg flash) s fun t => Returned l s t ∧ (t.r 0 = 0#32 ↔ D) ∧ t.mem = s.mem from H _ Iff.rfl
  intro D hD
  have f0 : flash.read .b 0x5f3#32 = 45#32 := by pword h
  have f1 : flash.read .b 0x5f4#32 = 110#32 := by pword h
  have f2 : flash.read .b 0x5f5#32 = 0#32 := by pword h
  -- the end of the function
  have fin : ∀ (u : State) (a b : Word), u.pc = 0x0000058a#32 → u.it = 0 → u.r 2 = a → u.r 14 = l → u.r 13 = s.r 13 →
      (∀ j : Reg, 4 ≤ j.val → j.val ≤ 11 → u.r j = s.r j) → u.mem = s.mem →
      flash.read .b (u.r 1) = b → (u.r 1 = 0x5f3#32 ∨ u.r 1 = 0x5f4#32 ∨ u.r 1 = 0x5f5#32) → (a - b = 0#32 ↔ D) →
      Reach (cfg flash) u fun t => Returned l s t ∧ (t.r 0 = 0#32 ↔ D) ∧ t.mem = s.mem := by
    intro u a b upc uit u2 u14 u13 uk um ub ur hab
    have load : u.load (cfg flash) (cfg flash).strict .b (u.r 1) = .ok (b, u) := by
      rw [← ub]
      rcases ur with e | e | e <;> rw [e] <;> exact plain_load_rom (by decide) (by decide)
    hstep (i58a h) [upc, load]
    hstep (i58c h) [u2]
    hstep (i58e h) [u14, hl.bx]
    exact .done ⟨⟨rfl, uit, by simp [u13], by keeps uk⟩, by simpa using hab, um⟩
  have b32 : ∀ (a : Byte) (n : Nat), n < 256 → (a.setWidth 32 = BitVec.ofNat 32 n ↔ a = BitVec.ofNat 8 n) := by
    intro a n hn
    rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := a.isLt; omega
  have at_ : ∀ i ≤ bs.length, ∀ (t : State) (st : Bool), t.load (cfg flash) st .b (BitVec.ofNat 32 (p + i)) =
      .ok ((t.mem (BitVec.ofNat 32 (p + i))).setWidth 32, t) := fun i hi t st => ldb (by omega) (by omega) t st
  have a0 := at_ 0 (by omega)
  simp only [Nat.add_zero] at a0
  match bs, hb, at_, hD with
  | [], hb, _, hD =>
    have z := hb.zero
    simp only [List.length_nil, Nat.add_zero] at z
    hstep (i570 h) [hpc, h0, a0, z]
    hstep (i572 h) []
    hstep (i588 h) []
    refine fin _ 0#32 45#32 ?_ hit ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rfl
    · simp
    · simp [h14]
    · simp
    · keeps fun _ _ _ => rfl
    · rfl
    · simp [h1, f0]
    · simp [h1]
    · rw [← hD]; simp
  | a :: w, hb, at_, hD =>
    have e0 := hb.bytes 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at e0
    have na : ¬ a.setWidth 32 = 0#32 := byte_ne_zero fun e => hb.nonzero (e ▸ List.mem_cons_self)
    hstep (i570 h) [hpc, h0, a0, e0]
    hstep (i572 h) [na]
    hstep (i574 h) [h0]
    hstep (i576 h) []
    hstep (i578 h) [h1, f0]
    hstep (i57a h) []
    by_cases ha : a = 45#8
    · subst ha
      have e45 : (45#8).setWidth 32 = 45#32 := rfl
      have a1 := at_ 1 (by simp)
      hstep (i57c h) [Cond.holds, subFlags]
      match w, hb, at_, hD, a1 with
      | [], hb, _, hD, a1 =>
        have z := hb.zero
        simp only [List.length_singleton] at z
        hstep (i57e h) [ad_add p 1, a1, z]
        hstep (i582 h) [h1]
        hstep (i584 h) []
        hstep (i586 h) [Cond.holds, subFlags]
        hstep (i588 h) []
        refine fin _ 0#32 110#32 ?_ hit ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rfl
        · simp
        · simp [h14]
        · simp
        · keeps fun _ _ _ => rfl
        · rfl
        · simp [f1]
        · simp
        · rw [← hD]; simp
      | b :: w, hb, at_, hD, a1 =>
        have e1 := hb.bytes 1 (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at e1
        have nb : ¬ b.setWidth 32 = 0#32 := byte_ne_zero fun e => hb.nonzero (e ▸ .tail _ List.mem_cons_self)
        hstep (i57e h) [ad_add p 1, a1, e1]
        hstep (i582 h) [h1]
        hstep (i584 h) []
        hstep (i586 h) [Cond.holds, subFlags, nb]
        hstep (i578 h) [f1]
        hstep (i57a h) []
        by_cases hbn : b = 110#8
        · subst hbn
          have a2 := at_ 2 (by simp)
          hstep (i57c h) [Cond.holds, subFlags]
          match w, hb, hD, a2 with
          | [], hb, hD, a2 =>
            have z := hb.zero
            simp only [List.length_cons, List.length_nil] at z
            hstep (i57e h) [ad_add, a2, z, Nat.add_assoc]
            hstep (i582 h) []
            hstep (i584 h) []
            hstep (i586 h) [Cond.holds, subFlags]
            hstep (i588 h) []
            refine fin _ 0#32 0#32 ?_ hit ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rfl
            · simp
            · simp [h14]
            · simp
            · keeps fun _ _ _ => rfl
            · rfl
            · simp [f2]
            · simp
            · rw [← hD]; simp
          | c :: w, hb, hD, a2 =>
            have e2 := hb.bytes 2 (by simp)
            simp only [List.getElem_cons_succ, List.getElem_cons_zero] at e2
            have nc : ¬ c.setWidth 32 = 0#32 :=
              byte_ne_zero fun e => hb.nonzero (e ▸ .tail _ (.tail _ List.mem_cons_self))
            hstep (i57e h) [ad_add, a2, e2, Nat.add_assoc]
            hstep (i582 h) []
            hstep (i584 h) []
            hstep (i586 h) [Cond.holds, subFlags, nc]
            hstep (i578 h) [f2]
            hstep (i57a h) []
            hstep (i57c h) [Cond.holds, subFlags, nc]
            refine fin _ (c.setWidth 32) 0#32 ?_ hit ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rfl
            · simp
            · simp [h14]
            · simp
            · keeps fun _ _ _ => rfl
            · rfl
            · simp [f2]
            · simp
            · rw [← hD]
              constructor
              · intro e; exact absurd (sub_eq e) nc
              · intro e; injection e with _ e; injection e with _ e; cases e
        · have hne' : ¬ b.setWidth 32 - 110#32 = 0#32 := fun e => hbn ((b32 b 110 (by decide)).mp (sub_eq e))
          hstep (i57c h) [Cond.holds, subFlags, hne']
          refine fin _ (b.setWidth 32) 110#32 ?_ hit ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rfl
          · simp
          · simp [h14]
          · simp
          · keeps fun _ _ _ => rfl
          · rfl
          · simp [f1]
          · simp
          · rw [← hD]
            constructor
            · intro e; exact absurd e hne'
            · intro e; injection e with _ e; injection e with e; exact absurd e hbn
    · have hne : ¬ a.setWidth 32 = 45#32 := fun e => ha ((b32 a 45 (by decide)).mp e)
      have hne' : ¬ a.setWidth 32 - 45#32 = 0#32 := fun e => hne (sub_eq e)
      hstep (i57c h) [Cond.holds, subFlags, hne']
      refine fin _ (a.setWidth 32) 45#32 ?_ hit ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rfl
      · simp
      · simp [h14]
      · simp
      · keeps fun _ _ _ => rfl
      · rfl
      · simp [h1, f0]
      · simp [h1]
      · rw [← hD]
        constructor
        · intro e; exact absurd (sub_eq e) hne
        · intro e; injection e with e; exact absurd e ha

theorem fflush (hl : Link l) (hpc : s.pc = 0x000002ee#32) (hit : s.it = 0) (h14 : s.r 14 = l) :
    Reach (cfg flash) s fun t => Returned l s t ∧ t.r 0 = 0#32 ∧ t.mem = s.mem := by
  hstep (i2ee h) [hpc]
  hstep (i2f0 h) [h14, hl.bx]
  exact .done ⟨⟨rfl, hit, by simp, by keeps fun _ _ _ => rfl⟩, by simp, rfl⟩

theorem ferror (hl : Link l) (hpc : s.pc = 0x000002f2#32) (hit : s.it = 0) (h14 : s.r 14 = l) :
    Reach (cfg flash) s fun t => Returned l s t ∧ t.r 0 = 0#32 ∧ t.mem = s.mem := by
  hstep (i2f2 h) [hpc]
  hstep (i2f4 h) [h14, hl.bx]
  exact .done ⟨⟨rfl, hit, by simp, by keeps fun _ _ _ => rfl⟩, by simp, rfl⟩

theorem fclose (hl : Link l) (hpc : s.pc = 0x000002ea#32) (hit : s.it = 0) (h14 : s.r 14 = l) :
    Reach (cfg flash) s fun t => Returned l s t ∧ t.r 0 = 0#32 ∧ t.mem = s.mem := by
  hstep (i2ea h) [hpc]
  hstep (i2ec h) [h14, hl.bx]
  exact .done ⟨⟨rfl, hit, by simp, by keeps fun _ _ _ => rfl⟩, by simp, rfl⟩

/-- `fshut` finds no error and returns 0. -/
theorem fshut (hl : Link l) (hpc : s.pc = 0x00000180#32) (hit : s.it = 0) (h13 : s.r 13 = 0x2000FFF8#32)
    (h14 : s.r 14 = l) :
    Reach (cfg flash) s fun t => Returned l s t ∧ t.r 0 = 0#32 ∧ Frame [(0x2000FF00, 0x2000FFF8)] s.mem t.mem := by
  hstep (i180 h) [hpc, h13]
  hstep (i182 h) []
  hstep (i184 h) []
  hstep (i186 h) []
  hstep (i188 h) []
  refine Reach.seq (fflush h (l := 0x18d#32) (by decide) rfl hit (by simp)) ?_
  rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
  obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
  simp at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
  hstep (i18c h) [t1]
  hstep (i18e h) []
  refine Reach.seq (ferror h (l := 0x193#32) (by decide) rfl t2 (by simp)) ?_
  rintro u ⟨⟨u1, u2, u3, u4⟩, u5, u6⟩
  obtain ⟨j4, j5, j6, j7, j8, j9, j10, j11⟩ := each u4
  simp [k4, k5, k6, k7, k8, k9, k10, k11, t3] at u1 u3 j4 j5 j6 j7 j8 j9 j10 j11
  hstep (i192 h) [u1, u5]
  hstep (i1aa h) []
  hstep (i1ac h) []
  refine Reach.seq (fclose h (l := 0x1b1#32) (by decide) rfl u2 (by simp)) ?_
  rintro v ⟨⟨v1, v2, v3, v4⟩, v5, v6⟩
  obtain ⟨m4, m5, m6, m7, m8, m9, m10, m11⟩ := each v4
  simp [j4, j5, j6, j7, j8, j9, j10, j11, u3] at v1 v3 m4 m5 m6 m7 m8 m9 m10 m11
  have hm : v.mem = t.mem := v6.trans u6
  rw [t6] at hm
  hstep (i1b0 h) [v1, v5]
  hstep (i1c4 h) []
  hstep (i1c6 h) [v3, hm, h14, hl.bx]
  refine .done ⟨⟨rfl, v2, by simp [h13], ?_⟩, by simp, by frames⟩
  exact keep_of (by simp) (by simp) (by simp [m6]) (by simp) (by simp [m8]) (by simp [m9])
    (by simp [m10]) (by simp [m11])

/-! ### `main` -/

/-- The loop over the words. `w` is the word that R1 points to, `ws` are the ones after it. -/
theorem words : ∀ (ws : List (List Byte)) (w : List Byte) (p q : Nat) (o : List Byte) (first : Bool) (s : State),
    s.pc = 0x00000094#32 → s.it = 0 → s.r 1 = BitVec.ofNat 32 p → s.r 5 = 0x20000000#32 →
    s.r 6 = BitVec.ofNat 32 q → s.r 13 = 0x2000FFE0#32 → 0x20020008 ≤ p → p + w.length < 0x20021000 →
    Str s.mem p w → Args s.mem q ws → 0x20000030 ≤ q → q + 4 * ws.length + 4 ≤ 0x20000054 → q % 4 = 0 →
    s.mem.read .b 0x2000002C#32 = (if first then 0#32 else 1#32) → o.length + w.length + 1 + total ws ≤ 4096 →
    Stdout s.mem → Out s.mem o →
    Reach (cfg flash) s fun t => t.pc = 0x000000a2#32 ∧ t.it = 0 ∧ t.r 13 = 0x2000FFE0#32 ∧
      (∀ j : Reg, 8 ≤ j.val → j.val ≤ 11 → t.r j = s.r j) ∧
      Out t.mem (o ++ (if first then [] else [32#8]) ++ w ++ tails ws) ∧
      Frame (wordRange 0x2000FFE0) s.mem t.mem := by
  intro ws
  induction ws with
  | nil =>
    intro w p q o first s hpc hit h1 h5 h6 h13 hp hp' hw hargs hq hq' hq4 hfl ho hs hout
    simp only [Args] at hargs
    simp only [total] at ho
    simp only [List.length_nil] at hq'
    hstep (i094 h) [hpc, h5]
    hstep (i096 h) []
    refine Reach.seq (putword h (l := 0x9b#32) (p := p) (bs := w) (o := o) (first := first) (by decide) rfl hit
      (by simp) (by simp [h1]) (by simp [h13]) (by simp) hp hp' hw hfl (by omega) hs hout) ?_
    rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7⟩
    have hc : Clear (wordRange 0x2000FFE0) := by simp [Clear, wordRange, touched, outRange]
    have hld := ldw (p := .v7m) (flash := flash) (a := q) (by omega) (by omega) hq4
    have hrd := read_word_ad (q := q) t7 (by omega) fun r hr => by have := (hc r hr).1; omega
    obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
    simp [h5, h6, h13] at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
    hstep (i09a h) [t1, k6, hld, hrd, hargs, ad_add]
    hstep (i09e h) []
    hstep (i0a0 h) [Cond.holds, subFlags]
    refine .done ⟨rfl, t2, by simp [t3], ?_, by simpa [tails] using t5, t7⟩
    intro j a b
    have h1 : j ≠ 1 := by rintro rfl; exact absurd a (by decide)
    have h0 : j ≠ 0 := by rintro rfl; exact absurd a (by decide)
    have h6 : j ≠ 6 := by rintro rfl; exact absurd a (by decide)
    have h14 : j ≠ 14 := by rintro rfl; exact absurd b (by decide)
    have := t4 j (by omega) b
    simpa [h0, h1, h6, h14] using this
  | cons w' ws ih =>
    intro w p q o first s hpc hit h1 h5 h6 h13 hp hp' hw hargs hq hq' hq4 hfl ho hs hout
    obtain ⟨⟨p', a1, a2, a3, a4⟩, a5⟩ := hargs
    simp only [total] at ho
    simp only [List.length_cons] at hq'
    hstep (i094 h) [hpc, h5]
    hstep (i096 h) []
    refine Reach.seq (putword h (l := 0x9b#32) (p := p) (bs := w) (o := o) (first := first) (by decide) rfl hit
      (by simp) (by simp [h1]) (by simp [h13]) (by simp) hp hp' hw hfl (by omega) hs hout) ?_
    rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7⟩
    have hc : Clear (wordRange 0x2000FFE0) := by simp [Clear, wordRange, touched, outRange]
    have hld := ldw (p := .v7m) (flash := flash) (a := q) (by omega) (by omega) hq4
    have hrd := read_word_ad (q := q) t7 (by omega) fun r hr => by have := (hc r hr).1; omega
    have hnz := ad_ne_zero (n := p') (by omega) (by omega)
    obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
    simp [h5, h6, h13] at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
    hstep (i09a h) [t1, k6, hld, hrd, a1, ad_add]
    hstep (i09e h) []
    hstep (i0a0 h) [Cond.holds, subFlags, hnz]
    refine Reach.seq (ih w' p' (q + 4) _ false _ rfl t2 (by simp) (by simp [k5]) (by simp) (by simp [t3]) a2 a3
      (a4.frame t7 (by omega) fun i hi r hr => by have := (hc r hr).2; omega)
      (a5.frame t7 hc (by omega) (by omega)) (by omega) (by omega) (by omega) t6 ?_ ((t7.word (by decide)).trans hs) t5) ?_
    · cases first <;> simp <;> omega
    rintro u ⟨u1, u2, u3, u4, u5, u6⟩
    refine .done ⟨u1, u2, u3, ?_, ?_, t7.trans u6⟩
    · intro j a b
      rw [u4 j a b]
      have h1 : j ≠ 1 := by rintro rfl; exact absurd a (by decide)
      have h0 : j ≠ 0 := by rintro rfl; exact absurd a (by decide)
      have h6 : j ≠ 6 := by rintro rfl; exact absurd a (by decide)
      have h14 : j ≠ 14 := by rintro rfl; exact absurd b (by decide)
      have := t4 j (by omega) b
      simpa [h0, h1, h6, h14] using this
    · simpa [tails] using u5

/-- What `main` changes: the name for error messages, the flag of `putword`, output and stack. -/
def mainRange : List (Nat × Nat) := (0x20000028, 0x2000002D) :: touched 0x2000FF00 0x2000FFF8

omit h in
theorem toMain {m m' : Mem} (hf : Frame (wordRange 0x2000FFE0) m m') : Frame mainRange m m' := by
  refine hf.mono fun a ha => ?_
  simp only [wordRange, mainRange, touched, In] at ha ⊢
  rcases ha with x | x | x
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr x)

/-- The caller's registers in the frame of `main`. -/
structure Saved (l : Word) (s : State) (m : Mem) : Prop where
  r8 : m.read .w 0x2000FFE0#32 = s.r 8
  r4 : m.read .w 0x2000FFE4#32 = s.r 4
  r5 : m.read .w 0x2000FFE8#32 = s.r 5
  r6 : m.read .w 0x2000FFEC#32 = s.r 6
  r7 : m.read .w 0x2000FFF0#32 = s.r 7
  lr : m.read .w 0x2000FFF4#32 = l

omit h in
theorem Saved.frame {R} {m m' : Mem} (hs : Saved l s m) (hf : Frame R m m')
    (hR : ∀ r ∈ R, r.2 ≤ 0x2000FFE0 ∨ 0x2000FFF8 ≤ r.1) : Saved l s m' := by
  have k : ∀ q, 0x2000FFE0 ≤ q → q ≤ 0x2000FFF4 → m'.read .w (BitVec.ofNat 32 q) = m.read .w (BitVec.ofNat 32 q) :=
    fun q h1 h2 => read_word_ad hf (by omega) fun r hr => by have := hR r hr; omega
  exact ⟨(k 0x2000FFE0 (by decide) (by decide)).trans hs.r8, (k 0x2000FFE4 (by decide) (by decide)).trans hs.r4,
    (k 0x2000FFE8 (by decide) (by decide)).trans hs.r5, (k 0x2000FFEC (by decide) (by decide)).trans hs.r6,
    (k 0x2000FFF0 (by decide) (by decide)).trans hs.r7, (k 0x2000FFF4 (by decide) (by decide)).trans hs.lr⟩

/-- What `main` achieves, seen from the state `s` at its entry. -/
def Ends (l : Word) (s : State) (out : List Byte) (t : State) : Prop :=
  Returned l s t ∧ t.r 0 = 0#32 ∧ Out t.mem out ∧ Frame mainRange s.mem t.mem

/-- The end of `main`. -/
theorem main_end {u : State} (hl : Link l) (h13 : s.r 13 = 0x2000FFF8#32) (hpc : u.pc = 0x000000ae#32) (hit : u.it = 0)
    (hsp : u.r 13 = 0x2000FFE0#32) (hk : ∀ j : Reg, 9 ≤ j.val → j.val ≤ 11 → u.r j = s.r j)
    (hsv : Saved l s u.mem) (hout : Out u.mem o) (ho : o.length ≤ 4096) (hf : Frame mainRange s.mem u.mem) :
    Reach (cfg flash) u (Ends l s o) := by
  have k9 := hk 9 (by decide) (by decide); have k10 := hk 10 (by decide) (by decide)
  have k11 := hk 11 (by decide) (by decide)
  hstep (i0ae h) [hpc]
  hstep (i0b2 h) []
  hstep (i0b6 h) []
  hstep (i0ba h) []
  hstep (i0be h) [hsp, hsv.r8]
  hstep (i0c2 h) [hsv.r4, hsv.r5, hsv.r6, hsv.r7, hsv.lr]
  hstep (i0c6 h) [Cond.holds]
  refine Reach.seq (fshut h hl rfl hit (by simp) (by simp)) ?_
  rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
  obtain ⟨m4, m5, m6, m7, m8, m9, m10, m11⟩ := each t4
  simp [k9, k10, k11] at t1 t3 m4 m5 m6 m7 m8 m9 m10 m11
  exact .done ⟨⟨t1, t2, by simp [t3, h13], keep_of m4 m5 m6 m7 m8 m9 m10 m11⟩, t5,
    hout.frame t6 ho (by simp), hf.trans (t6.stack.mono fun _ => .inr)⟩

/-- The newline, and the end. -/
theorem main_newline {u : State} (hl : Link l) (h13 : s.r 13 = 0x2000FFF8#32) (hpc : u.pc = 0x000000a8#32) (hit : u.it = 0)
    (hsp : u.r 13 = 0x2000FFE0#32) (hk : ∀ j : Reg, 9 ≤ j.val → j.val ≤ 11 → u.r j = s.r j)
    (hsv : Saved l s u.mem) (hout : Out u.mem o) (ho : o.length + 1 ≤ 4096) (hs : Stdout u.mem)
    (hf : Frame mainRange s.mem u.mem) : Reach (cfg flash) u (Ends l s (o ++ [10#8])) := by
  hstep (i0a8 h) [hpc]
  hstep (i0aa h) []
  refine Reach.seq (putchar h (l := 0xaf#32) (b := 10#8) (o := o) (by decide) rfl hit (by simp) (by simp [hsp]) (by simp)
    ho hs hout) ?_
  rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
  refine main_end h hl h13 t1 t2 (by simpa [hsp] using t3) ?_
    (hsv.frame t6 (by simp [touched, outRange])) t5 (by simpa using ho)
    (hf.trans ((t6.grow (Nat.le_refl _) (by decide)).mono fun _ => .inr))
  intro j a b
  rw [← hk j a b]
  have h0 : j ≠ 0 := by rintro rfl; exact absurd a (by decide)
  have h14 : j ≠ 14 := by rintro rfl; exact absurd b (by decide)
  simpa [h0, h14] using t4 j (by omega) b

/-- `main`, entered through `rt_main` with the array of pointers in R1. -/
theorem main_ {name : List Byte} {args : List (List Byte)} (hl : Link l) (hpc : s.pc = 0x000001fc#32) (hit : s.it = 0)
    (h1 : s.r 1 = 0x20000030#32) (h13 : s.r 13 = 0x2000FFF8#32) (h14 : s.r 14 = l)
    (hargs : Args s.mem 0x20000030 (name :: args)) (hn : args.length ≤ 7) (ho : total args + 1 ≤ 4096)
    (hs : Stdout s.mem) (hfl : s.mem.read .b 0x2000002C#32 = 0#32) (hout : Out s.mem []) :
    Reach (cfg flash) s (Ends l s (echo args)) := by
  obtain ⟨⟨p0, a1, a2, a3, a4⟩, a5⟩ := hargs
  have hz := ad_ne_zero (n := p0) (by omega) (by omega)
  -- up to the test of argv[1]
  have start : ∀ v, s.mem.read .w 0x20000034#32 = v → Reach (cfg flash) s fun u => u.pc = 0x0000005e#32 ∧ u.it = 0 ∧
      u.r 0 = v ∧ u.r 1 = 0x20000030#32 ∧ u.r 6 = 1#32 ∧ u.r 13 = 0x2000FFE0#32 ∧
      (∀ j : Reg, 9 ≤ j.val → j.val ≤ 11 → u.r j = s.r j) ∧ Saved l s u.mem ∧
      Frame [(0x20000028, 0x2000002C), (0x2000FF00, 0x2000FFF8)] s.mem u.mem := by
    intro v hv
    hstep (i1fc h) [hpc, Cond.holds]
    hstep (i040 h) [h13]
    hstep (i042 h) []
    hstep (i044 h) []
    hstep (i048 h) [h1, a1]
    hstep (i04a h) []
    hstep (i04e h) []
    hstep (i052 h) []
    hstep (i054 h) []
    hstep (i056 h) []
    hitstep (i058 h) [Cond.holds, subFlags, hz]
    hstep (i05a h) [h1, hv]
    refine .done ⟨rfl, rfl, by simp, by simp [h1], by simp, by simp, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by frames⟩
    · intro j a b
      have : j = 9 ∨ j = 10 ∨ j = 11 := by
        rcases j with ⟨j, hj⟩; simp only [Fin.ext_iff] at *; omega
      rcases this with rfl | rfl | rfl <;> simp
    all_goals simp (disch := decide) [read_write_disj, Size.trunc, h14]
  have hc : Clear [(0x20000028, 0x2000002C), (0x2000FF00, 0x2000FFF8)] := by simp [Clear]
  have hm : ∀ {m m' : Mem}, Frame [(0x20000028, 0x2000002C), (0x2000FF00, 0x2000FFF8)] m m' → Frame mainRange m m' :=
    fun hf => hf.mono fun a ha => by
      simp only [mainRange, touched, In] at ha ⊢
      rcases ha with x | x | x
      · exact .inl (by omega)
      · exact .inr (.inl x)
      · exact x.elim
  have flagOf : ∀ {m : Mem}, Frame [(0x20000028, 0x2000002C), (0x2000FF00, 0x2000FFF8)] s.mem m →
      m.read .b 0x2000002C#32 = 0#32 := fun hf => (hf.read (by decide)).trans hfl
  cases args with
  | nil =>
    simp only [Args] at a5
    refine Reach.seq (start 0#32 a5) ?_
    rintro u ⟨u1, u2, u0, ur1, u6, u13, uk, us, uf⟩
    hstep (i05e h) [u1, u0]
    simpa [echo] using main_newline h (o := []) hl h13 (u := { u with pc := 168#32 }) rfl u2 u13 uk us
      (hout.frame uf (by simp) (by simp)) (by simp) ((uf.word (by decide)).trans hs) (hm uf)
  | cons a as =>
    obtain ⟨⟨p, b1, b2, b3, b4⟩, b5⟩ := a5
    simp only [List.length_cons] at hn
    simp only [total] at ho
    have hpz := ad_ne_zero (n := p) (by omega) (by omega)
    refine Reach.seq (start _ b1) ?_
    rintro u ⟨u1, u2, u0, ur1, u6, u13, uk, us, uf⟩
    have b5' := b5.frame uf hc (by omega) (by omega)
    have b4' := b4.frame uf (by omega) fun i hi r hr => by have := (hc r hr).2; omega
    have b1' := (uf.word (p := 0x20000034#32) (by decide)).trans b1
    have hs' : Stdout u.mem := (uf.word (by decide)).trans hs
    have hout' := hout.frame uf (by simp) (by simp)
    hstep (i05e h) [u1, u0, hpz]
    hstep (i060 h) [ur1]
    hstep (i062 h) [ur1, u6]
    hstep (i066 h) []
    hstep (i06a h) []
    hstep (i06e h) []
    refine Reach.seq (strcmp_n h (l := 0x73#32) (p := p) (bs := a) (by decide) rfl u2 (by simp [u0]) (by simp) (by simp)
      (by omega) (by omega) b4') ?_
    rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
    simp only at t6
    obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
    simp [u6, u13] at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
    have kk : ∀ j : Reg, 9 ≤ j.val → j.val ≤ 11 → t.r j = s.r j := by
      intro j a b
      rw [← uk j a b]
      have h4 : j ≠ 4 := by rintro rfl; exact absurd a (by decide)
      have h5 : j ≠ 5 := by rintro rfl; exact absurd a (by decide)
      have h1 : j ≠ 1 := by rintro rfl; exact absurd a (by decide)
      have h14 : j ≠ 14 := by rintro rfl; exact absurd b (by decide)
      simpa [h1, h4, h5, h14] using t4 j (by omega) b
    hstep (i072 h) [t1]
    by_cases ha : a = [45#8, 110#8]
    · have hr := t5.mpr ha
      have e : echo (a :: as) = join as := by simp only [echo]; rw [ite_eq_left ha]
      rw [e]
      have hsv := us
      have hou := hout'
      rw [← t6] at hsv hou
      cases as with
      | nil =>
        have b5' : u.mem.read .w 0x20000038#32 = 0#32 := b5'
        hstep (i074 h) [hr]
        hstep (i078 h) [clz_zero]
        hstep (i07a h) [k4, t6, b5']
        hstep (i07e h) []
        hstep (i0a2 h) [hr]
        hstep (i0a6 h) [Cond.holds, subFlags]
        refine main_end h hl h13 ?_ t2 (by simp [t3]) ?_ us hout' (by simp [join]) (hm uf)
        · rfl
        · intro j a b
          rw [← kk j a b]
          have h0 : j ≠ 0 := by rintro rfl; exact absurd a (by decide)
          have h1 : j ≠ 1 := by rintro rfl; exact absurd a (by decide)
          have h8 : j ≠ 8 := by rintro rfl; exact absurd a (by decide)
          simp [h0, h1, h8]
      | cons b bs =>
        obtain ⟨⟨p', c1, c2, c3, c4⟩, c5⟩ := b5'
        have c1 : u.mem.read .w 0x20000038#32 = BitVec.ofNat 32 p' := c1
        have hpz' := ad_ne_zero (n := p') (by omega) (by omega)
        simp only [total] at ho
        simp only [List.length_cons] at hn
        hstep (i074 h) [hr]
        hstep (i078 h) [clz_zero]
        hstep (i07a h) [k4, t6, c1]
        hstep (i07e h) [hpz']
        hstep (i080 h) []
        hstep (i082 h) [k6]
        hstep (i086 h) [k5]
        hstep (i088 h) []
        hstep (i08c h) []
        hstep (i08e h) []
        hstep (i092 h) []
        refine Reach.seq (words h bs b p' 0x2000003C [] true _ rfl t2 (by simp) (by simp) (by simp) (by simp [t3]) c2 c3
          c4 c5 (by decide) (by omega) (by decide)
          (flagOf uf) (by simp; omega) hs' hout') ?_
        rintro v ⟨v1, v2, v3, v4, v5, v6⟩
        have v8 := v4 8 (by decide) (by decide)
        simp at v5 v6 v8
        hstep (i0a2 h) [v1, v8, hr]
        hstep (i0a6 h) [Cond.holds, subFlags]
        have hlen := tails_length bs
        refine main_end h hl h13 ?_ v2 v3 ?_ (us.frame v6 (by simp [wordRange, touched, outRange])) v5
          (by simp [join]; omega) ((hm uf).trans (toMain v6))
        · rfl
        · intro j a b
          rw [← kk j a b]
          have h0 : j ≠ 0 := by rintro rfl; exact absurd a (by decide)
          have h1 : j ≠ 1 := by rintro rfl; exact absurd a (by decide)
          have h5 : j ≠ 5 := by rintro rfl; exact absurd a (by decide)
          have h6 : j ≠ 6 := by rintro rfl; exact absurd a (by decide)
          have h8 : j ≠ 8 := by rintro rfl; exact absurd a (by decide)
          simpa [h0, h1, h5, h6, h8] using v4 j (by omega) b
    · have hr : ¬ t.r 0 = 0#32 := fun e => ha (t5.mp e)
      hstep (i074 h) []
      hstep (i078 h) [clz_ne_zero hr]
      hstep (i07a h) [k4, t6, b1']
      hstep (i07e h) [hpz]
      hstep (i080 h) []
      hstep (i082 h) [k6]
      hstep (i086 h) [k5]
      hstep (i088 h) []
      hstep (i08c h) []
      hstep (i08e h) []
      hstep (i092 h) []
      refine Reach.seq (words h as a p 0x20000038 [] true _ rfl t2 (by simp) (by simp) (by simp) (by simp [t3]) b2 b3
        (by simpa [t6] using b4') (by simpa [t6] using b5') (by decide) (by omega) (by decide)
        (by simpa [t6] using flagOf uf) (by simp; omega) (by simpa [t6] using hs') (by simpa [t6] using hout')) ?_
      rintro v ⟨v1, v2, v3, v4, v5, v6⟩
      have v8 := v4 8 (by decide) (by decide)
      simp [t6] at v5 v6 v8
      hstep (i0a2 h) [v1, v8]
      hstep (i0a6 h) [Cond.holds, subFlags, hr]
      have e : echo (a :: as) = a ++ tails as ++ [10#8] := by simp only [echo]; rw [ite_eq_right ha]; rfl
      rw [e]
      have hlen := tails_length as
      refine main_newline h hl h13 ?_ v2 v3 ?_ (us.frame v6 (by simp [wordRange, touched, outRange])) v5
        (by simp; omega) ((v6.word (by decide)).trans hs') ((hm uf).trans (toMain v6))
      · rfl
      · intro j a b
        rw [← kk j a b]
        have h0 : j ≠ 0 := by rintro rfl; exact absurd a (by decide)
        have h1 : j ≠ 1 := by rintro rfl; exact absurd a (by decide)
        have h5 : j ≠ 5 := by rintro rfl; exact absurd a (by decide)
        have h6 : j ≠ 6 := by rintro rfl; exact absurd a (by decide)
        have h8 : j ≠ 8 := by rintro rfl; exact absurd a (by decide)
        simpa [h0, h1, h5, h6, h8] using v4 j (by omega) b

/-! ### `reset` -/

/-- Skipping a string: R3 goes one byte beyond its zero. -/
theorem skip (hp : 0x20000000 ≤ p) (hq : p + bs.length < 0x20400000) :
    ∀ k i s, i + k = bs.length → Str s.mem p bs → s.pc = 0x000002c8#32 → s.it = 0 → s.r 3 = BitVec.ofNat 32 (p + i) →
      Reach (cfg flash) s fun t => t.pc = 0x000002d0#32 ∧ t.it = 0 ∧ t.r 3 = BitVec.ofNat 32 (p + bs.length + 1) ∧
        (∀ j : Reg, j ≠ 3 → j ≠ 4 → t.r j = s.r j) ∧ t.mem = s.mem := by
  intro k
  induction k with
  | zero =>
    intro i s hi hm hpc hit h3
    have hi : i = bs.length := by omega
    subst hi
    have a := ldb (p := .v7m) (flash := flash) (a := p + bs.length) (by omega) (by omega)
    hstep (i2c8 h) [hpc, h3, a, hm.zero, ad_add]
    hstep (i2cc h) []
    hstep (i2ce h) [Cond.holds, subFlags]
    exact .done ⟨rfl, hit, by simp, fun j a b => by simp [a, b], rfl⟩
  | succ k ih =>
    intro i s hi hm hpc hit h3
    have a := ldb (p := .v7m) (flash := flash) (a := p + i) (by omega) (by omega)
    have hb := hm.bytes i (by omega)
    have hz : ¬ bs[i].setWidth 32 = 0#32 := byte_ne_zero fun e => hm.nonzero (e ▸ List.getElem_mem _)
    hstep (i2c8 h) [hpc, h3, a, hb, ad_add]
    hstep (i2cc h) []
    hstep (i2ce h) [Cond.holds, subFlags, hz]
    refine Reach.seq (ih (i + 1) _ (by omega) hm rfl hit (by simp [Nat.add_assoc])) ?_
    rintro t ⟨t1, t2, t3, t4, t5⟩
    exact .done ⟨t1, t2, t3, fun j a b => by rw [t4 j a b]; simp [a, b], t5⟩

omit h in
theorem slot (i : Nat) (hi : i < 16) : 0x20000030#32 + BitVec.ofNat 32 i <<< 2 = BitVec.ofNat 32 (0x20000030 + 4 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

/-- The loop that fills `argv`, from string number `i` on. -/
theorem build {n : Nat} (hn : n ≤ 8) : ∀ (ws : List (List Byte)) (w : List Byte) (p i : Nat) (s : State),
    i + ws.length + 1 = n → Layout s.mem p (w :: ws) → 0x20020008 ≤ p → p + total (w :: ws) ≤ 0x20021000 →
    s.pc = 0x000002c4#32 → s.it = 0 → s.r 0 = BitVec.ofNat 32 n → s.r 1 = 0x20000030#32 → s.r 2 = BitVec.ofNat 32 i →
    s.r 3 = BitVec.ofNat 32 p →
    Reach (cfg flash) s fun t => t.pc = 0x000002d6#32 ∧ t.it = 0 ∧
      (∀ j : Reg, j ≠ 2 → j ≠ 3 → j ≠ 4 → t.r j = s.r j) ∧ Ptrs t.mem (0x20000030 + 4 * i) (w :: ws) ∧
      Frame [(0x20000030 + 4 * i, 0x20000054)] s.mem t.mem := by
  intro ws
  induction ws with
  | nil =>
    intro w p i s hi hl hp hq hpc hit h0 h1 h2 h3
    simp only [List.length_nil] at hi
    simp only [total] at hq
    have b := stw (p := .v7m) (flash := flash) (a := 0x20000030 + 4 * i) (by omega) (by omega) (by omega)
    have hs := slot i (by omega)
    have hf : Frame [(0x20000030 + 4 * i, 0x20000054)] s.mem
        (Mem.write s.mem .w (BitVec.ofNat 32 (0x20000030 + 4 * i)) (BitVec.ofNat 32 p)) := by
      refine Frame.write .refl fun a ha => ?_
      simp only [Size.bytes, BitVec.toNat_sub, toNat_ad (show 0x20000030 + 4 * i < 2 ^ 32 by omega)] at ha
      have := a.isLt; simp only [In]; omega
    have hstr := hl.1.frame hf (by omega) (by intro i hi; simp; omega)
    hstep (i2c4 h) [hpc, h1, h2, hs, b, h3]
    refine Reach.seq (skip h (p := p) (bs := w) (by omega) (by omega) w.length 0 _ (by omega) ?_ rfl hit (by simp [h3])) ?_
    · exact hstr
    rintro t ⟨t1, t2, t3, t4, t5⟩
    have r0 := t4 0 (by decide) (by decide)
    have r2 := t4 2 (by decide) (by decide)
    simp only [h0, h2] at r0 r2
    have e : i + 1 = n := by omega
    hstep (i2d0 h) [t1, r2, ad_add]
    hstep (i2d2 h) [r0, e]
    hstep (i2d4 h) [Cond.holds, subFlags]
    refine .done ⟨rfl, t2, fun j a b c => ?_, ⟨⟨p, ?_, hp, by omega, ?_⟩, trivial⟩, ?_⟩
    · have := t4 j b c; simpa [a, b, c] using this
    · simp only [t5]; rw [read_write_same]; rfl
    · simp only [t5]; exact hstr
    · simp only [t5]; exact hf
  | cons w' ws ih =>
    intro w p i s hi hl hp hq hpc hit h0 h1 h2 h3
    simp only [List.length_cons] at hi
    simp only [total] at hq
    have b := stw (p := .v7m) (flash := flash) (a := 0x20000030 + 4 * i) (by omega) (by omega) (by omega)
    have hs := slot i (by omega)
    have hf : Frame [(0x20000030 + 4 * i, 0x20000054)] s.mem
        (Mem.write s.mem .w (BitVec.ofNat 32 (0x20000030 + 4 * i)) (BitVec.ofNat 32 p)) := by
      refine Frame.write .refl fun a ha => ?_
      simp only [Size.bytes, BitVec.toNat_sub, toNat_ad (show 0x20000030 + 4 * i < 2 ^ 32 by omega)] at ha
      have := a.isLt; simp only [In]; omega
    have hstr := hl.1.frame hf (by omega) (by intro i hi; simp; omega)
    have hl2 := Layout.frame hf hl.2 (by omega) (by simp only [total]; omega) (by simp)
    hstep (i2c4 h) [hpc, h1, h2, hs, b, h3]
    refine Reach.seq (skip h (p := p) (bs := w) (by omega) (by omega) w.length 0 _ (by omega) ?_ rfl hit (by simp [h3])) ?_
    · exact hstr
    rintro t ⟨t1, t2, t3, t4, t5⟩
    have r0 := t4 0 (by decide) (by decide)
    have r1 := t4 1 (by decide) (by decide)
    have r2 := t4 2 (by decide) (by decide)
    simp only [h0, h1, h2] at r0 r1 r2
    have hne : ¬ BitVec.ofNat 32 (i + 1) = BitVec.ofNat 32 n := fun e => by
      have := (ad_inj (by omega) (by omega)).mp e; omega
    have hne' : ¬ BitVec.ofNat 32 (i + 1) - BitVec.ofNat 32 n = 0#32 := fun e => hne (sub_eq e)
    hstep (i2d0 h) [t1, r2, ad_add]
    hstep (i2d2 h) [r0]
    hstep (i2d4 h) [Cond.holds, subFlags, hne, hne']
    refine Reach.seq (ih w' (p + w.length + 1) (i + 1) _ (by omega) (by simp only [t5]; exact hl2) (by omega)
      (by simp only [total]; omega) rfl t2 (by simp [r0]) (by simp [r1]) (by simp) (by simp [t3])) ?_
    rintro u ⟨u1, u2, u3, u4, u5⟩
    simp only [t5] at u5
    have hf2 := u5.mono (R' := [(0x20000030 + 4 * i, 0x20000054)]) (fun a ha => by
      simp only [In, or_false] at ha ⊢; omega)
    refine .done ⟨u1, u2, fun j a b c => ?_, ⟨⟨p, ?_, hp, by omega, ?_⟩, ?_⟩, hf.trans hf2⟩
    · rw [u3 j a b c]; have := t4 j b c; simpa [a, b, c] using this
    · rw [read_word_ad u5 (by omega) (by simp; omega), read_write_same]; rfl
    · exact hstr.frame u5 (by omega) (by intro i hi; simp; omega)
    · exact u4

/-- `.data` is copied from flash: descriptor 1 for `stdout`. -/
theorem copy_data (hpc : s.pc = 0x00000250#32) (hit : s.it = 0) (h13 : s.r 13 = 0x20010000#32) :
    Reach (cfg flash) s fun t => t.pc = 0x0000027c#32 ∧ t.it = 0 ∧ t.r 0 = 0x20000028#32 ∧ t.r 13 = 0x2000FFF8#32 ∧
      Stdout t.mem ∧ Frame [(0x20000000, 0x20000028), (0x2000FF00, 0x20010000)] s.mem t.mem := by
  have w : flash.read .w 0x614#32 = 1#32 := by pword h
  hstep (i250 h) [hpc, h13]
  hstep (i252 h) []
  hstep (i254 h) []
  hstep (i258 h) []
  hstep (i25c h) []
  hstep (i260 h) []
  hstep (i264 h) []
  hstep (i266 h) [Cond.holds, subFlags]
  hstep (i268 h) []
  hstep (i26c h) []
  iterate 10
    hstep (i270 h) []
    hstep (i274 h) []
    hstep (i278 h) []
    hstep (i27a h) [Cond.holds, subFlags]
  refine .done ⟨rfl, hit, by simp, by simp, ?_, by frames⟩
  simp (disch := decide) [Stdout, read_write_disj, Size.trunc, w]

/-- `.bss` is cleared, and the output part of the mailbox. -/
theorem clear_bss (hpc : s.pc = 0x0000027c#32) (hit : s.it = 0) (h0 : s.r 0 = 0x20000028#32) (hs : Stdout s.mem) :
    Reach (cfg flash) s fun t => t.pc = 0x000002b2#32 ∧ t.it = 0 ∧ t.r 13 = s.r 13 ∧ t.r 2 = 0x20020000#32 ∧
      t.r 5 = 0x20021000#32 ∧ t.r 12 = 0#32 ∧ Stdout t.mem ∧ t.mem.read .b 0x2000002C#32 = 0#32 ∧
      t.mem.read .w 0x20021008#32 = 0#32 ∧ t.mem.read .w 0x2002100C#32 = 0#32 ∧
      Frame [(0x20000028, 0x20000058), (0x20021000, 0x20021010)] s.mem t.mem := by
  hstep (i27c h) [hpc]
  hstep (i280 h) []
  hstep (i284 h) [h0]
  hstep (i286 h) [Cond.holds, subFlags]
  hstep (i288 h) []
  hstep (i28a h) []
  iterate 12
    hstep (i28c h) [h0]
    hstep (i290 h) []
    hstep (i292 h) [Cond.holds, subFlags]
  hstep (i294 h) []
  hstep (i298 h) []
  hstep (i29c h) []
  hstep (i29e h) []
  hstep (i2a2 h) []
  hstep (i2a6 h) []
  hstep (i2aa h) []
  hstep (i2ae h) []
  refine .done ⟨rfl, hit, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, by frames⟩
  · simpa (disch := decide) [Stdout, read_write_disj] using hs
  · rw [show Mem.read _ .b 0x2000002C#32 = Mem.read (Mem.write s.mem .w 0x2000002C#32 0#32) .b 0x2000002C#32 from ?_]
    · simp [Mem.read, Mem.write]
    · simp (disch := decide) [read_write_disj]
      simp [Mem.read, Mem.write]
  · simp (disch := decide) [read_write_disj, Size.trunc]
  · simp (disch := decide) [read_write_disj, Size.trunc]

/-- What the program leaves in the mailbox when it is at rest: it is at a branch to itself, `done` is
1, the exit status 0, standard output is `out` and nothing is on standard error. -/
structure Final (flash : Mem) (out : List Byte) (t : State) : Prop where
  rest : step (cfg flash) t = .next t
  done : t.mem.read .w 0x20021000#32 = 1#32
  exit : t.mem.read .w 0x20021004#32 = 0#32
  out : Out t.mem out
  err : t.mem.read .w 0x2002100C#32 = 0#32

theorem run {name : List Byte} {args : List (List Byte)} (hpc : s.pc = 0x00000250#32) (hit : s.it = 0)
    (h13 : s.r 13 = 0x20010000#32) (hi : Input s.mem name args) (hn : args.length ≤ 7)
    (ht : total (name :: args) ≤ 256) : Reach (cfg flash) s (Final flash (echo args)) := by
  have hn' : ¬ BitVec.ofNat 32 (args.length + 1) = 0#32 := ad_ne_zero (by omega) (by omega)
  refine Reach.seq (copy_data h hpc hit h13) ?_
  rintro a ⟨a1, a2, a3, a4, a5, a6⟩
  refine Reach.seq (clear_bss h a1 a2 a3 a5) ?_
  rintro b ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
  have hin := (b11.word (p := 0x20020000#32) (by decide)).trans ((a6.word (by decide)).trans hi.count)
  have hl := (hi.strings.frame a6 (by decide) (by omega) (by simp)).frame b11 (by decide) (by omega) (by simp)
  hstep (i2b2 h) [b1, b4, hin]
  hstep (i2b4 h) []
  hstep (i2b8 h) []
  hstep (i2bc h) [hn']
  hstep (i2be h) [b4]
  hstep (i2c2 h) []
  refine Reach.seq (build h (n := args.length + 1) (by omega) args name 0x20020008 0 _ (by omega) hl (by decide)
    (by omega) rfl b2 (by simp) (by simp) (by simp) (by simp)) ?_
  rintro c ⟨c1, c2, c3, c4, c5⟩
  have c5 : Frame [(0x20000030, 0x20000054)] b.mem c.mem := c5
  have r0 := c3 0 (by decide) (by decide) (by decide)
  have r1 := c3 1 (by decide) (by decide) (by decide)
  have r5 := c3 5 (by decide) (by decide) (by decide)
  have r12 := c3 12 (by decide) (by decide) (by decide)
  have r13 := c3 13 (by decide) (by decide) (by decide)
  simp [b3, a4, b5, b6] at r0 r1 r5 r12 r13
  have hs := slot (args.length + 1) (by omega)
  have st := stw (p := .v7m) (flash := flash) (a := 0x20000030 + 4 * (args.length + 1)) (by omega) (by omega) (by omega)
  hstep (i2d6 h) [c1, r0, r1, r12, hs, st]
  hstep (i2da h) []
  have hf : Frame [(0x20000030 + 4 * (args.length + 1), 0x20000054)] c.mem
      (Mem.write c.mem .w (BitVec.ofNat 32 (0x20000030 + 4 * (args.length + 1))) 0#32) := by
    refine Frame.write .refl fun a ha => ?_
    simp only [Size.bytes, BitVec.toNat_sub, toNat_ad (show 0x20000030 + 4 * (args.length + 1) < 2 ^ 32 by omega)] at ha
    have := a.isLt; simp only [In]; omega
  have hf' := hf.mono (R' := [(0x20000030, 0x20000054)]) (fun a ha => by simp only [In, or_false] at ha ⊢; omega)
  have hg := c5.trans hf'
  have hargs : Args _ 0x20000030 (name :: args) :=
    (c4.frame hf (by simp; omega) (by simp)).close (by rw [List.length_cons]; exact read_write_same _ _ _ _)
  refine Reach.seq (main_ h (l := 0x2df#32) (name := name) (args := args) (by decide) rfl c2 (by simp [r1]) (by simp [r13]) (by simp)
    hargs hn (by simp only [total] at ht; omega) ((hg.word (by decide)).trans b7) ((hg.read (by decide)).trans b8)
    ⟨(hg.word (by decide)).trans b9, fun i hi => absurd hi (Nat.not_lt_zero i)⟩) ?_
  rintro d ⟨⟨d1, d2, d3, d4⟩, d5, d6, d7⟩
  have q5 := d4 5 (by decide) (by decide)
  simp [r5] at d1 q5
  have herr := (d7.word (p := 0x2002100C#32) (by decide)).trans ((hg.word (by decide)).trans b10)
  hstep (i2de h) [d1, d5, q5]
  hstep (i2e0 h) []
  hstep (i2e2 h) [q5]
  have hfe : Frame [(0x20021000, 0x20021008)] d.mem
    (Mem.write (Mem.write d.mem .w 0x20021004#32 0#32) .w 0x20021000#32 1#32) := by frames
  refine .done ⟨?_, by simp [Size.trunc], by simp (disch := decide) [read_write_disj, Size.trunc], d6.frame hfe ?_ (by simp),
    (hfe.word (by decide)).trans herr⟩
  · rw [step_at (i2e4 h) (by rfl) (by exact d2)]
    simp [exec, Cond.holds]
  · have := echo_length args
    simp only [total] at ht; omega

/-- **echo on ARMv7-M.** Reset the board from any state `s₀` whose memory has the arguments in the input
part of the mailbox: at most 7 of them after the program's name, C strings that take at most 256 bytes with
their zeros. The rest of memory, registers and flags are arbitrary. Then the program runs without a
fault to a branch to itself, with `done` set, status 0, the bytes `echo args` on standard output and
nothing on standard error. -/
theorem echo_v7m (s₀ : State) (name : List Byte) (args : List (List Byte)) (hi : Input s₀.mem name args)
    (hn : args.length ≤ 7) (ht : total (name :: args) ≤ 256) :
    ∃ s, reset (cfg flash) s₀ = .next s ∧ ∃ n t, Path (cfg flash) Any n s t ∧ Final flash (echo args) t := by
  have w0 : (cfg flash).rom.read .w 0#32 = 0x20010000#32 := by pword h
  have w1 : (cfg flash).rom.read .w 4#32 = 0x00000251#32 := by pword h
  refine ⟨_, reset_next w0 w1 (by decide) s₀, run h (name := name) (args := args) ?_ ?_ ?_ hi hn ht⟩
  · rfl
  · rfl
  · simp

end
end EchoV7m
