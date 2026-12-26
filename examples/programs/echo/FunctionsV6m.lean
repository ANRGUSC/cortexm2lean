import echo.CodeV6m
import echo.Spec
/-! The contracts of the functions of `echo`, ARMv6-M image. -/
namespace EchoV6m
open CortexM.Machine Echo

variable {flash : Mem} {s s₀ : State} {l : Word} {p sp i : Nat} {bs o : List Byte}

abbrev cfg (flash : Mem) : Config := plainBoard .v6m flash

section
variable (h : Holds flash image)
include h

/-! ### `strlen` -/

theorem strlen_loop (hl : Link l) (hp : 0x20000000 ≤ p) (hq : p + bs.length < 0x20400000)
    (hm : Str s₀.mem p bs) : ∀ k i s, i + k = bs.length → s.pc = 0x000004fe#32 → s.it = 0 →
      s.r 0 = BitVec.ofNat 32 p → s.r 1 = BitVec.ofNat 32 i → s.r 14 = l → s.r 13 = s₀.r 13 →
      (∀ j : Reg, 4 ≤ j.val → j.val ≤ 11 → s.r j = s₀.r j) → s.mem = s₀.mem →
      Reach (cfg flash) s fun t => Returned l s₀ t ∧ t.r 0 = BitVec.ofNat 32 bs.length ∧ t.mem = s₀.mem := by
  intro k
  induction k with
  | zero =>
    intro i s hi hpc hit h0 h1 h14 h13 hk hme
    have hi : i = bs.length := by omega
    subst hi
    have a := ldb (p := .v6m) (flash := flash) (a := p + bs.length) (by omega) (by omega)
    hstep (i4fe h) [hpc, h0, h1, ad_add, a, hme, hm.zero]
    hstep (i500 h) [h1, ad_add]
    hstep (i502 h) []
    hstep (i504 h) [Cond.holds, subFlags]
    hstep (i506 h) []
    hstep (i508 h) [h14, hl.bx]
    refine .done ⟨⟨rfl, hit, by simp [h13], by keeps hk⟩, ?_, rfl⟩
    simp [BitVec.ofNat_add, BitVec.add_sub_cancel]
  | succ k ih =>
    intro i s hi hpc hit h0 h1 h14 h13 hk hme
    have a := ldb (p := .v6m) (flash := flash) (a := p + i) (by omega) (by omega)
    have hb := hm.bytes i (by omega)
    have hz : ¬ bs[i].setWidth 32 = 0#32 := byte_ne_zero fun e => hm.nonzero (e ▸ List.getElem_mem _)
    hstep (i4fe h) [hpc, h0, h1, ad_add, a, hme, hb]
    hstep (i500 h) [h1, ad_add]
    hstep (i502 h) []
    hstep (i504 h) [Cond.holds, subFlags, hz]
    exact ih (i + 1) _ (by omega) rfl hit (by simp [h0]) (by simp [BitVec.ofNat_add]) (by simp [h14])
      (by simp [h13]) (by keeps hk) rfl

theorem strlen (hl : Link l) (hp : 0x20000000 ≤ p) (hq : p + bs.length < 0x20400000)
    (hm : Str s.mem p bs) (hpc : s.pc = 0x000004fc#32) (hit : s.it = 0) (h0 : s.r 0 = BitVec.ofNat 32 p)
    (h14 : s.r 14 = l) :
    Reach (cfg flash) s fun t => Returned l s t ∧ t.r 0 = BitVec.ofNat 32 bs.length ∧ t.mem = s.mem := by
  hstep (i4fc h) [hpc]
  exact strlen_loop h hl hp hq hm bs.length 0 _ (by omega) rfl hit (by simp [h0]) (by simp) (by simp [h14])
    (by simp) (by keeps fun _ _ _ => rfl) rfl

/-! ### `host_write` to standard output -/

theorem write_loop (hp : 0x20000000 ≤ p) (hq : p + bs.length < 0x20400000)
    (hdis : ∀ i < bs.length, ∀ r ∈ outRange, ¬ (r.1 ≤ p + i ∧ p + i < r.2)) :
    ∀ k i s o, i + k + 1 = bs.length → o.length + k + 1 ≤ 4096 → s.pc = 0x000001ec#32 → s.it = 0 →
      s.r 1 = BitVec.ofNat 32 (p + i) → s.r 2 = BitVec.ofNat 32 (k + 1) → s.r 3 = 0x20021008#32 →
      s.r 4 = 0x20021010#32 → Out s.mem o → Bytes s.mem p bs →
      Reach (cfg flash) s fun t => t.pc = 0x00000204#32 ∧ t.it = 0 ∧ t.r 13 = s.r 13 ∧
        (∀ j : Reg, 6 ≤ j.val → j.val ≤ 11 → t.r j = s.r j) ∧ Out t.mem (o ++ bs.drop i) ∧
        Frame outRange s.mem t.mem := by
  intro k
  induction k with
  | zero =>
    intro i s o hi ho hpc hit h1 h2 h3 h4 hout hb
    have a := ldb (p := .v6m) (flash := flash) (a := p + i) (by omega) (by omega)
    have b := stb (p := .v6m) (flash := flash) (a := 0x20021010 + o.length) (by omega) (by omega)
    have hl := hout.len
    have hs := len_shift (n := o.length) (by omega)
    have hbi := hb i (by omega)
    have hr := fun v => read_len (m := s.mem) (v := v) (n := o.length) (by omega)
    hstep (i1ec h) [hpc, h3, hl]
    hstep (i1ee h) [hs]
    hstep (i1f0 h) [Cond.holds, logicFlags]
    hstep (i1f2 h) [h1, a, hbi, ad_add]
    hstep (i1f4 h) [h3, hl]
    hstep (i1f6 h) [h4, ad_add, b]
    hstep (i1f8 h) [h3, hr, hl]
    hstep (i1fa h) [ad_add]
    hstep (i1fc h) [h3]
    hstep (i1fe h) [h1, ad_add]
    hstep (i200 h) [h2]
    hstep (i202 h) [Cond.holds, subFlags]
    have hd : bs.drop i = [bs[i]] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    have ne : ∀ j : Reg, 6 ≤ j.val → j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 5 := by
      intro j h5
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h5 (by decide)
    exact .done ⟨rfl, hit, by simp, fun j a _ => by simp [ne j a], hd ▸ hout.push (by omega), push_frame (by omega)⟩
  | succ k ih =>
    intro i s o hi ho hpc hit h1 h2 h3 h4 hout hb
    have a := ldb (p := .v6m) (flash := flash) (a := p + i) (by omega) (by omega)
    have b := stb (p := .v6m) (flash := flash) (a := 0x20021010 + o.length) (by omega) (by omega)
    have hl := hout.len
    have hs := len_shift (n := o.length) (by omega)
    have hbi := hb i (by omega)
    have hr := fun v => read_len (m := s.mem) (v := v) (n := o.length) (by omega)
    have hz := ad_ne_zero (n := k + 1) (by omega) (by omega)
    have hz1 := ad_sub_one (k + 1)
    hstep (i1ec h) [hpc, h3, hl]
    hstep (i1ee h) [hs]
    hstep (i1f0 h) [Cond.holds, logicFlags]
    hstep (i1f2 h) [h1, a, hbi, ad_add]
    hstep (i1f4 h) [h3, hl]
    hstep (i1f6 h) [h4, ad_add, b]
    hstep (i1f8 h) [h3, hr, hl]
    hstep (i1fa h) [ad_add]
    hstep (i1fc h) [h3]
    hstep (i1fe h) [h1, ad_add]
    hstep (i200 h) [h2, hz1]
    hstep (i202 h) [Cond.holds, subFlags, hz, hz1]
    have hf := push_frame (m := s.mem) (v := bs[i].setWidth 32) (w := BitVec.ofNat 32 (o.length + 1))
      (n := o.length) (by omega)
    refine Reach.seq (ih (i + 1) _ (o ++ [bs[i]]) (by omega) (by simp; omega) rfl hit
      (by simp [Nat.add_assoc]) (by simp)
      (by simp [h3]) (by simp [h4]) (hout.push (by omega))
      (hb.frame hf (by omega) hdis)) ?_
    rintro t ⟨t1, t2, t3, t4, t5, t6⟩
    have ne : ∀ j : Reg, 6 ≤ j.val → j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 5 := by
      intro j h5
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h5 (by decide)
    refine .done ⟨t1, t2, by simpa using t3, fun j a b => by rw [t4 j a b]; simp [ne j a], ?_, hf.trans t6⟩
    have hd : bs.drop i = bs[i] :: bs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    rw [hd]; simpa using t5

/-- `host_write(1, p, n)` appends the bytes to the output. -/
theorem host_write (hl : Link l) (hsp : sp = 0x2000FFA8 ∨ sp = 0x2000FFB0 ∨ sp = 0x2000FFC0) (hn : 0 < bs.length)
    (hp : 0x20000000 ≤ p) (hq : p + bs.length < 0x20400000) (ho : o.length + bs.length ≤ 4096)
    (hdis : ∀ i < bs.length, ∀ r ∈ touched (sp - 16) sp, ¬ (r.1 ≤ p + i ∧ p + i < r.2))
    (hpc : s.pc = 0x000001d0#32) (hit : s.it = 0) (h0 : s.r 0 = 1#32) (h1 : s.r 1 = BitVec.ofNat 32 p)
    (h2 : s.r 2 = BitVec.ofNat 32 bs.length) (h13 : s.r 13 = BitVec.ofNat 32 sp) (h14 : s.r 14 = l)
    (hout : Out s.mem o) (hb : Bytes s.mem p bs) :
    Reach (cfg flash) s fun t => Returned l s t ∧ Out t.mem (o ++ bs) ∧
      Frame (touched (sp - 16) sp) s.mem t.mem := by
  have c0 : flash.read .w 0x208#32 = 0x20021008#32 := by pword h
  have hz : ¬ BitVec.ofNat 32 bs.length = 0#32 := ad_ne_zero hn (by omega)
  obtain ⟨n, hn'⟩ : ∃ n, bs.length = n + 1 := ⟨bs.length - 1, by omega⟩
  have hd : ∀ i < bs.length, ∀ r ∈ outRange, ¬ (r.1 ≤ p + i ∧ p + i < r.2) := fun i hi r hr =>
    hdis i hi r (.tail _ hr)
  rcases hsp with rfl | rfl | rfl
  · hstep (i1d0 h) [hpc, h13]
    hstep (i1d2 h) []
    hstep (i1d4 h) [c0]
    hstep (i1d6 h) [h0]
    hstep (i1d8 h) [Cond.holds, subFlags]
    hstep (i1de h) []
    hstep (i1e0 h) []
    hstep (i1e2 h) [h0]
    hstep (i1e4 h) [Cond.holds, subFlags]
    hstep (i1e8 h) [h2]
    hstep (i1ea h) [Cond.holds, subFlags, hz]
    refine Reach.seq (write_loop h hp hq hd n 0 _ o (by omega) (by omega) rfl hit (by simp [h1])
      (by simp [h2, hn']) (by simp) (by simp) ?_ ?_) ?_
    · refine hout.frame (R := [(0x2000ff98, 0x2000ffa8)]) ?_ (by omega) (by simp)
      frames
    · refine hb.frame (R := [(0x2000ff98, 0x2000ffa8)]) ?_ (by omega) fun i hi r hr => hdis i hi r (by simp at hr; simp [touched, hr])
      frames
    rintro t ⟨t1, t2, t3, t4, t5, t6⟩
    have w0 := t6.word (p := 0x2000ff98#32) (by decide)
    have w1 := t6.word (p := 0x2000ff9c#32) (by decide)
    have w2 := t6.word (p := 0x2000ffa0#32) (by decide)
    have w3 := t6.word (p := 0x2000ffa4#32) (by decide)
    simp (disch := decide) [read_write_disj, Size.trunc] at t3 w0 w1 w2 w3
    hstep (i204 h) [t1, t3, w0, w1, w2, w3, hl.bx, h14]
    refine .done ⟨⟨rfl, t2, by simp [h13], ?_⟩, by simpa using t5, ?_⟩
    · have k6 := t4 6 (by decide) (by decide); have k8 := t4 8 (by decide) (by decide)
      have k9 := t4 9 (by decide) (by decide); have k10 := t4 10 (by decide) (by decide)
      have k11 := t4 11 (by decide) (by decide)
      simp at k6 k8 k9 k10 k11
      exact keep_of (by simp) (by simp) (by simp [k6]) (by simp) (by simp [k8]) (by simp [k9])
        (by simp [k10]) (by simp [k11])
    · refine Frame.trans (Frame.stack (lo := 0x2000ff98) (sp := 0x2000ffa8) ?_) (t6.mono fun _ => .inr)
      frames
  · hstep (i1d0 h) [hpc, h13]
    hstep (i1d2 h) []
    hstep (i1d4 h) [c0]
    hstep (i1d6 h) [h0]
    hstep (i1d8 h) [Cond.holds, subFlags]
    hstep (i1de h) []
    hstep (i1e0 h) []
    hstep (i1e2 h) [h0]
    hstep (i1e4 h) [Cond.holds, subFlags]
    hstep (i1e8 h) [h2]
    hstep (i1ea h) [Cond.holds, subFlags, hz]
    refine Reach.seq (write_loop h hp hq hd n 0 _ o (by omega) (by omega) rfl hit (by simp [h1])
      (by simp [h2, hn']) (by simp) (by simp) ?_ ?_) ?_
    · refine hout.frame (R := [(0x2000ffa0, 0x2000ffb0)]) ?_ (by omega) (by simp)
      frames
    · refine hb.frame (R := [(0x2000ffa0, 0x2000ffb0)]) ?_ (by omega) fun i hi r hr => hdis i hi r (by simp at hr; simp [touched, hr])
      frames
    rintro t ⟨t1, t2, t3, t4, t5, t6⟩
    have w0 := t6.word (p := 0x2000ffa0#32) (by decide)
    have w1 := t6.word (p := 0x2000ffa4#32) (by decide)
    have w2 := t6.word (p := 0x2000ffa8#32) (by decide)
    have w3 := t6.word (p := 0x2000ffac#32) (by decide)
    simp (disch := decide) [read_write_disj, Size.trunc] at t3 w0 w1 w2 w3
    hstep (i204 h) [t1, t3, w0, w1, w2, w3, hl.bx, h14]
    refine .done ⟨⟨rfl, t2, by simp [h13], ?_⟩, by simpa using t5, ?_⟩
    · have k6 := t4 6 (by decide) (by decide); have k8 := t4 8 (by decide) (by decide)
      have k9 := t4 9 (by decide) (by decide); have k10 := t4 10 (by decide) (by decide)
      have k11 := t4 11 (by decide) (by decide)
      simp at k6 k8 k9 k10 k11
      exact keep_of (by simp) (by simp) (by simp [k6]) (by simp) (by simp [k8]) (by simp [k9])
        (by simp [k10]) (by simp [k11])
    · refine Frame.trans (Frame.stack (lo := 0x2000ffa0) (sp := 0x2000ffb0) ?_) (t6.mono fun _ => .inr)
      frames
  · hstep (i1d0 h) [hpc, h13]
    hstep (i1d2 h) []
    hstep (i1d4 h) [c0]
    hstep (i1d6 h) [h0]
    hstep (i1d8 h) [Cond.holds, subFlags]
    hstep (i1de h) []
    hstep (i1e0 h) []
    hstep (i1e2 h) [h0]
    hstep (i1e4 h) [Cond.holds, subFlags]
    hstep (i1e8 h) [h2]
    hstep (i1ea h) [Cond.holds, subFlags, hz]
    refine Reach.seq (write_loop h hp hq hd n 0 _ o (by omega) (by omega) rfl hit (by simp [h1])
      (by simp [h2, hn']) (by simp) (by simp) ?_ ?_) ?_
    · refine hout.frame (R := [(0x2000ffb0, 0x2000ffc0)]) ?_ (by omega) (by simp)
      frames
    · refine hb.frame (R := [(0x2000ffb0, 0x2000ffc0)]) ?_ (by omega) fun i hi r hr => hdis i hi r (by simp at hr; simp [touched, hr])
      frames
    rintro t ⟨t1, t2, t3, t4, t5, t6⟩
    have w0 := t6.word (p := 0x2000ffb0#32) (by decide)
    have w1 := t6.word (p := 0x2000ffb4#32) (by decide)
    have w2 := t6.word (p := 0x2000ffb8#32) (by decide)
    have w3 := t6.word (p := 0x2000ffbc#32) (by decide)
    simp (disch := decide) [read_write_disj, Size.trunc] at t3 w0 w1 w2 w3
    hstep (i204 h) [t1, t3, w0, w1, w2, w3, hl.bx, h14]
    refine .done ⟨⟨rfl, t2, by simp [h13], ?_⟩, by simpa using t5, ?_⟩
    · have k6 := t4 6 (by decide) (by decide); have k8 := t4 8 (by decide) (by decide)
      have k9 := t4 9 (by decide) (by decide); have k10 := t4 10 (by decide) (by decide)
      have k11 := t4 11 (by decide) (by decide)
      simp at k6 k8 k9 k10 k11
      exact keep_of (by simp) (by simp) (by simp [k6]) (by simp) (by simp [k8]) (by simp [k9])
        (by simp [k10]) (by simp [k11])
    · refine Frame.trans (Frame.stack (lo := 0x2000ffb0) (sp := 0x2000ffc0) ?_) (t6.mono fun _ => .inr)
      frames

/-! ### `fputc`, `putchar`, `fputs` -/

/-- `stdout` is open on descriptor 1. -/
def Stdout (m : Mem) : Prop := m.read .w 0x20000000#32 = 1#32

theorem fputc {b : Byte} (hl : Link l) (hpc : s.pc = 0x000002f6#32) (hit : s.it = 0)
    (h0 : s.r 0 = b.setWidth 32) (h1 : s.r 1 = 0x20000000#32) (h13 : s.r 13 = 0x2000ffc0#32) (h14 : s.r 14 = l)
    (ho : o.length + 1 ≤ 4096) (hs : Stdout s.mem) (hout : Out s.mem o) :
    Reach (cfg flash) s fun t => Returned l s t ∧ Out t.mem (o ++ [b]) ∧
      Frame (touched 0x2000FF00 0x2000ffc0) s.mem t.mem := by
  unfold Stdout at hs
  hstep (i2f6 h) [hpc, h13]
  hstep (i2f8 h) []
  hstep (i2fa h) []
  hstep (i2fc h) []
  hstep (i2fe h) [h0]
  hstep (i300 h) [h1, hs]
  hstep (i302 h) []
  hstep (i304 h) []
  hstep (i306 h) []
  refine Reach.seq (host_write h (l := 0x30b#32) (sp := 0x2000ffa8) (p := 0x2000ffac) (bs := [b]) (o := o)
    (by decide) (by simp) (by simp) (by decide) (by simp) (by simpa using ho) (by simp [touched, outRange]) rfl hit
    (by simp) (by simp) (by simp) (by simp) (by simp) ?_ ?_) ?_
  · refine hout.frame (R := [(0x2000FF00, 0x2000ffc0)]) ?_ (by omega) (by simp)
    frames
  · exact Bytes.single (by decide)
  rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
  have w0 := t6.word (p := 0x2000ffb0#32) (by decide)
  have w1 := t6.word (p := 0x2000ffb4#32) (by decide)
  have w2 := t6.word (p := 0x2000ffb8#32) (by decide)
  have w3 := t6.word (p := 0x2000ffbc#32) (by decide)
  obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
  simp (disch := decide) [read_write_disj, Size.trunc] at t1 t3 w0 w1 w2 w3 k4 k5 k6 k7 k8 k9 k10 k11
  hstep (i30a h) [t1, k4]
  hstep (i30c h) [t3]
  hstep (i30e h) [w0, w1, w2, w3, h14, hl.bx]
  refine .done ⟨⟨rfl, t2, by simp [h13], ?_⟩, t5, ?_⟩
  · exact keep_of (by simp) (by simp [k5]) (by simp) (by simp) (by simp [k8]) (by simp [k9])
      (by simp [k10]) (by simp [k11])
  · refine Frame.trans (Frame.stack (lo := 0x2000FF00) (sp := 0x2000ffc0) ?_) (t6.grow (by decide) (by decide))
    frames

theorem putchar {b : Byte} (hl : Link l) (hpc : s.pc = 0x00000310#32) (hit : s.it = 0)
    (h0 : s.r 0 = b.setWidth 32) (h13 : s.r 13 = 0x2000ffd8#32) (h14 : s.r 14 = l)
    (ho : o.length + 1 ≤ 4096) (hs : Stdout s.mem) (hout : Out s.mem o) :
    Reach (cfg flash) s fun t => Returned l s t ∧ Out t.mem (o ++ [b]) ∧
      Frame (touched 0x2000FF00 0x2000ffd8) s.mem t.mem := by
  unfold Stdout at hs
  have c0 : flash.read .w 0x32c#32 = 0x20000000#32 := by pword h
  hstep (i310 h) [hpc, h13]
  hstep (i312 h) []
  hstep (i314 h) []
  hstep (i316 h) []
  hstep (i318 h) [h0]
  hstep (i31a h) [c0]
  hstep (i31c h) [hs]
  hstep (i31e h) []
  hstep (i320 h) []
  hstep (i322 h) []
  refine Reach.seq (host_write h (l := 0x327#32) (sp := 0x2000ffc0) (p := 0x2000ffc4) (bs := [b]) (o := o)
    (by decide) (by simp) (by simp) (by decide) (by simp) (by simpa using ho) (by simp [touched, outRange]) rfl hit
    (by simp) (by simp) (by simp) (by simp) (by simp) ?_ ?_) ?_
  · refine hout.frame (R := [(0x2000FF00, 0x2000ffd8)]) ?_ (by omega) (by simp)
    frames
  · exact Bytes.single (by decide)
  rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
  have w0 := t6.word (p := 0x2000ffc8#32) (by decide)
  have w1 := t6.word (p := 0x2000ffcc#32) (by decide)
  have w2 := t6.word (p := 0x2000ffd0#32) (by decide)
  have w3 := t6.word (p := 0x2000ffd4#32) (by decide)
  obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
  simp (disch := decide) [read_write_disj, Size.trunc] at t1 t3 w0 w1 w2 w3 k4 k5 k6 k7 k8 k9 k10 k11
  hstep (i326 h) [t1, k4]
  hstep (i328 h) [t3]
  hstep (i32a h) [w0, w1, w2, w3, h14, hl.bx]
  refine .done ⟨⟨rfl, t2, by simp [h13], ?_⟩, t5, ?_⟩
  · exact keep_of (by simp) (by simp [k5]) (by simp) (by simp) (by simp [k8]) (by simp [k9])
      (by simp [k10]) (by simp [k11])
  · refine Frame.trans (Frame.stack (lo := 0x2000FF00) (sp := 0x2000ffd8) ?_) (t6.grow (by decide) (by decide))
    frames

/-- `fputs(p, stdout)` -/
theorem fputs (hl : Link l) (hpc : s.pc = 0x00000330#32) (hit : s.it = 0)
    (h0 : s.r 0 = BitVec.ofNat 32 p) (h1 : s.r 1 = 0x20000000#32) (h13 : s.r 13 = 0x2000FFC0#32) (h14 : s.r 14 = l)
    (hp : 0x20020008 ≤ p) (hq : p + bs.length < 0x20021000) (hb : Str s.mem p bs)
    (ho : o.length + bs.length ≤ 4096) (hs : Stdout s.mem) (hout : Out s.mem o) :
    Reach (cfg flash) s fun t => Returned l s t ∧ Out t.mem (o ++ bs) ∧
      Frame (touched 0x2000FF00 0x2000FFC0) s.mem t.mem := by
  unfold Stdout at hs
  have hdis : ∀ i ≤ bs.length, ∀ r ∈ touched 0x2000FF00 0x2000FFC0, ¬ (r.1 ≤ p + i ∧ p + i < r.2) := by
    intro i hi; simp [touched, outRange]; omega
  hstep (i330 h) [hpc, h13]
  hstep (i332 h) []
  hstep (i334 h) []
  hstep (i336 h) []
  hstep (i338 h) []
  refine Reach.seq (strlen h (l := 0x33d#32) (p := p) (bs := bs) (by decide) (by omega) (by omega)
    (hb.frame (R := touched 0x2000FF00 0x2000FFC0) ?_ (by omega) hdis) rfl hit (by simp [h0]) (by simp)) ?_
  · refine Frame.stack ?_
    frames
  rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
  obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
  simp [h0, h1] at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
  have hf1 : Frame [(0x2000FF00, 0x2000FFC0)] s.mem t.mem := by
    rw [t6]
    frames
  have hf0 := hf1.stack
  have w0 : t.mem.read .w 0x2000FFB0#32 = s.r 4 := by rw [t6]; simp (disch := decide) [read_write_disj, Size.trunc]
  have w1 : t.mem.read .w 0x2000FFB4#32 = s.r 5 := by rw [t6]; simp (disch := decide) [read_write_disj, Size.trunc]
  have w2 : t.mem.read .w 0x2000FFB8#32 = s.r 7 := by rw [t6]; simp (disch := decide) [read_write_disj, Size.trunc]
  have w3 : t.mem.read .w 0x2000FFBC#32 = s.r 14 := by rw [t6]; simp (disch := decide) [read_write_disj, Size.trunc]
  have hs' : t.mem.read .w 0x20000000#32 = 1#32 := (hf0.word (by decide)).trans hs
  rcases Nat.eq_zero_or_pos bs.length with hz | hz
  · have hbs : bs = [] := List.length_eq_zero_iff.mp hz
    subst hbs
    hstep (i33c h) [t1, t5]
    hstep (i33e h) [Cond.holds, subFlags]
    hstep (i34a h) []
    hstep (i34c h) [t3, w0, w1, w2, w3, h14, hl.bx]
    refine .done ⟨⟨rfl, t2, by simp [h13], ?_⟩, ?_, hf0⟩
    · exact keep_of (by simp) (by simp) (by simp [k6]) (by simp) (by simp [k8]) (by simp [k9])
        (by simp [k10]) (by simp [k11])
    · simpa using hout.frame hf1 (by omega) (by simp)
  · have hz' : ¬ BitVec.ofNat 32 bs.length = 0#32 := ad_ne_zero hz (by omega)
    hstep (i33c h) [t1, t5]
    hstep (i33e h) [Cond.holds, subFlags, hz']
    hstep (i340 h) [t5]
    hstep (i342 h) [k5, hs']
    hstep (i344 h) [k4]
    hstep (i346 h) []
    refine Reach.seq (host_write h (l := 0x34b#32) (sp := 0x2000FFB0) (p := p) (bs := bs) (o := o)
      (by decide) (by simp) hz (by omega) (by omega) ho ?_ rfl t2
      (by simp) (by simp) (by simp) (by simp [t3]) (by simp)
      (hout.frame hf1 (by omega) (by simp)) (hb.bytes.frame hf0 (by omega) fun i hi => hdis i (by omega))) ?_
    · intro i hi; simp [touched, outRange]; omega
    rintro u ⟨⟨u1, u2, u3, u4⟩, u5, u6⟩
    obtain ⟨j4, j5, j6, j7, j8, j9, j10, j11⟩ := each u4
    simp [k4, k5, k6, k7, k8, k9, k10, k11, t3] at u1 u3 j4 j5 j6 j7 j8 j9 j10 j11
    have v0 := (u6.word (p := 0x2000FFB0#32) (by decide)).trans w0
    have v1 := (u6.word (p := 0x2000FFB4#32) (by decide)).trans w1
    have v2 := (u6.word (p := 0x2000FFB8#32) (by decide)).trans w2
    have v3 := (u6.word (p := 0x2000FFBC#32) (by decide)).trans w3
    hstep (i34a h) [u1]
    hstep (i34c h) [u3, v0, v1, v2, v3, h14, hl.bx]
    refine .done ⟨⟨rfl, u2, by simp [h13], ?_⟩, u5, hf0.trans (u6.grow (by decide) (by decide))⟩
    exact keep_of (by simp) (by simp) (by simp [j6]) (by simp) (by simp [j8]) (by simp [j9])
      (by simp [j10]) (by simp [j11])


/-- `putword(stdout, p)` writes a space unless it is the first word, and the word. -/
theorem putword {first : Bool} (hl : Link l) (hpc : s.pc = 0x00000194#32) (hit : s.it = 0)
    (h0 : s.r 0 = 0x20000000#32) (h1 : s.r 1 = BitVec.ofNat 32 p) (h13 : s.r 13 = 0x2000FFD8#32) (h14 : s.r 14 = l)
    (hp : 0x20020008 ≤ p) (hq : p + bs.length < 0x20021000) (hb : Str s.mem p bs)
    (hfl : s.mem.read .b 0x2000002C#32 = if first then 0#32 else 1#32)
    (ho : o.length + bs.length + 1 ≤ 4096) (hs : Stdout s.mem) (hout : Out s.mem o) :
    Reach (cfg flash) s fun t => Returned l s t ∧ Out t.mem (o ++ (if first then [] else [32#8]) ++ bs) ∧
      t.mem.read .b 0x2000002C#32 = 1#32 ∧ Frame (wordRange 0x2000FFD8) s.mem t.mem := by
  have hdis : ∀ i ≤ bs.length, ∀ r ∈ touched 0x2000FF00 0x2000FFD8, ¬ (r.1 ≤ p + i ∧ p + i < r.2) := by
    intro i hi; simp [touched, outRange]; omega
  have c0 : flash.read .w 0x1c0#32 = 0x2000002C#32 := by pword h
  -- the second half, from the call of fputs on
  have rest : ∀ (u : State) (o : List Byte), u.pc = 0x000001ae#32 → u.it = 0 → u.r 5 = BitVec.ofNat 32 p →
      u.r 4 = 0x20000000#32 → u.r 6 = 0x2000002C#32 → u.r 13 = 0x2000FFC0#32 →
      (∀ j : Reg, 8 ≤ j.val → j.val ≤ 11 → u.r j = s.r j) →
      u.mem.read .w 0x2000FFC4#32 = s.r 4 → u.mem.read .w 0x2000FFC8#32 = s.r 5 →
      u.mem.read .w 0x2000FFCC#32 = s.r 6 → u.mem.read .w 0x2000FFD0#32 = s.r 7 → u.mem.read .w 0x2000FFD4#32 = l →
      o.length + bs.length ≤ 4096 → Out u.mem o → Frame (touched 0x2000FF00 0x2000FFD8) s.mem u.mem →
      Reach (cfg flash) u fun t => Returned l s t ∧ Out t.mem (o ++ bs) ∧
        t.mem.read .b 0x2000002C#32 = 1#32 ∧ Frame (wordRange 0x2000FFD8) s.mem t.mem := by
    intro u o upc uit u5 u4 u6 u13 uk w1 w2 w3 w4 w5 ho uout uf
    hstep (i1ae h) [upc, u5]
    hstep (i1b0 h) [u4]
    hstep (i1b2 h) []
    refine Reach.seq (fputs h (l := 0x1b7#32) (p := p) (bs := bs) (o := o) (by decide) rfl uit (by simp) (by simp)
      (by simp [u13]) (by simp) hp hq (hb.frame uf (by omega) hdis) ho ((uf.word (by decide)).trans hs) uout) ?_
    rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
    obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
    have e8 := uk 8 (by decide) (by decide); have e9 := uk 9 (by decide) (by decide)
    have e10 := uk 10 (by decide) (by decide); have e11 := uk 11 (by decide) (by decide)
    simp [u4, u5, u6, u13, e8, e9, e10, e11] at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
    have v1 := (t6.word (p := 0x2000FFC4#32) (by decide)).trans w1
    have v2 := (t6.word (p := 0x2000FFC8#32) (by decide)).trans w2
    have v3 := (t6.word (p := 0x2000FFCC#32) (by decide)).trans w3
    have v4 := (t6.word (p := 0x2000FFD0#32) (by decide)).trans w4
    have v5 := (t6.word (p := 0x2000FFD4#32) (by decide)).trans w5
    hstep (i1b6 h) [t1]
    hstep (i1b8 h) [k6]
    hstep (i1ba h) [t3]
    hstep (i1bc h) [v1, v2, v3, v4, v5, hl.bx]
    have hfr : Frame [(0x2000002C, 0x2000002D)] t.mem (Mem.write t.mem .b 0x2000002c#32 1#32) := by frames
    refine .done ⟨⟨rfl, t2, by simp [h13], ?_⟩, ?_, by simp [Size.trunc], ?_⟩
    · exact keep_of (by simp) (by simp) (by simp) (by simp) (by simp [k8]) (by simp [k9])
        (by simp [k10]) (by simp [k11])
    · exact t5.frame hfr (by simpa using ho) (by simp)
    · exact ((toWord uf (by decide)).trans (toWord t6 (by decide))).trans (hfr.mono fun _ => Or.imp id False.elim)
  have prologue : Reach (cfg flash) s fun u => u.pc = 0x000001a4#32 ∧ u.it = 0 ∧ u.r 5 = BitVec.ofNat 32 p ∧
      u.r 4 = 0x20000000#32 ∧ u.r 6 = 0x2000002C#32 ∧ u.r 13 = 0x2000FFC0#32 ∧
      (∀ j : Reg, 8 ≤ j.val → j.val ≤ 11 → u.r j = s.r j) ∧
      u.mem.read .w 0x2000FFC4#32 = s.r 4 ∧ u.mem.read .w 0x2000FFC8#32 = s.r 5 ∧
      u.mem.read .w 0x2000FFCC#32 = s.r 6 ∧ u.mem.read .w 0x2000FFD0#32 = s.r 7 ∧ u.mem.read .w 0x2000FFD4#32 = l ∧
      u.f.z = !first ∧ Frame [(0x2000FF00, 0x2000FFD8)] s.mem u.mem := by
    hstep (i194 h) [hpc, h13]
    hstep (i196 h) []
    hstep (i198 h) []
    hstep (i19a h) [h1]
    hstep (i19c h) [h0]
    hstep (i19e h) [c0]
    hstep (i1a0 h) [hfl]
    hstep (i1a2 h) []
    refine .done ⟨rfl, hit, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j a b
      have : j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by
        rcases j with ⟨j, hj⟩; simp only [Fin.ext_iff] at *; omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    · simp (disch := decide) [read_write_disj, Size.trunc]
    · simp (disch := decide) [read_write_disj, Size.trunc]
    · simp (disch := decide) [read_write_disj, Size.trunc]
    · simp (disch := decide) [read_write_disj, Size.trunc]
    · simp (disch := decide) [read_write_disj, Size.trunc, h14]
    · cases first <;> simp [subFlags]
    · frames
  refine Reach.seq prologue ?_
  rintro u ⟨u1, u2, u5, u4, u6, u13, uk, w1, w2, w3, w4, w5, uz, uf⟩
  have uout := hout.frame uf (by omega) (by simp)
  cases first with
  | true =>
    hstep (i1a4 h) [u1, Cond.holds, uz]
    refine rest _ o ?_ u2 u5 u4 u6 u13 uk w1 w2 w3 w4 w5 (by omega) uout uf.stack
    rfl
  | false =>
    hstep (i1a4 h) [u1, Cond.holds, uz]
    hstep (i1a6 h) []
    hstep (i1a8 h) [u4]
    hstep (i1aa h) []
    refine Reach.seq (fputc h (l := 0x1af#32) (b := 32#8) (o := o) (by decide) rfl u2 (by simp) (by simp)
      (by simp [u13]) (by simp) (by omega) ((uf.word (by decide)).trans hs) uout) ?_
    rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
    obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
    simp [u4, u5, u6, u13] at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
    have r := rest t (o ++ [32#8]) t1 t2 k5 k4 k6 t3 ?_
      ((t6.word (by decide)).trans w1) ((t6.word (by decide)).trans w2)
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
theorem strcmp_n (hl : Link l) (hpc : s.pc = 0x0000050a#32) (hit : s.it = 0)
    (h0 : s.r 0 = BitVec.ofNat 32 p) (h1 : s.r 1 = 0x597#32) (h13 : s.r 13 = 0x2000FFD8#32) (h14 : s.r 14 = l)
    (hp : 0x20020008 ≤ p) (hq : p + bs.length < 0x20021000) (hb : Str s.mem p bs) :
    Reach (cfg flash) s fun t => Returned l s t ∧ (t.r 0 = 0#32 ↔ bs = [45#8, 110#8]) ∧
      Frame [(0x2000FF00, 0x2000FFD8)] s.mem t.mem := by
  suffices H : ∀ D : Prop, (bs = [45#8, 110#8] ↔ D) →
      Reach (cfg flash) s fun t => Returned l s t ∧ (t.r 0 = 0#32 ↔ D) ∧
        Frame [(0x2000FF00, 0x2000FFD8)] s.mem t.mem from H _ Iff.rfl
  intro D hD
  have f0 : flash.read .b 0x597#32 = 45#32 := by pword h
  have f1 : flash.read .b 0x598#32 = 110#32 := by pword h
  have f2 : flash.read .b 0x599#32 = 0#32 := by pword h
  have ne : ∀ j : Reg, 8 ≤ j.val → j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 7 := by
    intro j h5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h5 (by decide)
  hstep (i50a h) [hpc, h13]
  -- the memory with the pushed registers
  generalize hM : Mem.write _ .w 0x2000ffd4#32 (s.r 14) = M
  have hf : Frame [(0x2000FF00, 0x2000FFD8)] s.mem M := by subst hM; frames
  have w0 : M.read .w 0x2000FFC8#32 = s.r 4 := by subst hM; simp (disch := decide) [read_write_disj, Size.trunc]
  have w1 : M.read .w 0x2000FFCC#32 = s.r 6 := by subst hM; simp (disch := decide) [read_write_disj, Size.trunc]
  have w2 : M.read .w 0x2000FFD0#32 = s.r 7 := by subst hM; simp (disch := decide) [read_write_disj, Size.trunc]
  have w3 : M.read .w 0x2000FFD4#32 = l := by subst hM; simp (disch := decide) [read_write_disj, Size.trunc, h14]
  have hb : Str M p bs := hb.frame hf (by omega) (by intro i hi; simp; omega)
  -- the end of the function
  have fin : ∀ (u : State) (a b : Word), u.pc = 0x0000052e#32 → u.it = 0 → u.r 2 = a → u.r 13 = 0x2000FFC8#32 →
      (∀ j : Reg, 8 ≤ j.val → u.r j = (upd s.r 13 0x2000FFC8#32) j ∧ u.r 5 = s.r 5) → u.mem = M →
      flash.read .b (u.r 1) = b → (u.r 1 = 0x597#32 ∨ u.r 1 = 0x598#32 ∨ u.r 1 = 0x599#32) → (a - b = 0#32 ↔ D) →
      Reach (cfg flash) u fun t => Returned l s t ∧ (t.r 0 = 0#32 ↔ D) ∧
        Frame [(0x2000FF00, 0x2000FFD8)] s.mem t.mem := by
    intro u a b upc uit u2 u13 uk um ub ur hab
    have load : u.load (cfg flash) (cfg flash).strict .b (u.r 1) = .ok (b, u) := by
      rw [← ub]
      rcases ur with e | e | e <;> rw [e] <;> exact plain_load_rom (by decide) (by decide)
    have k8 := uk 8 (by decide); have k9 := uk 9 (by decide); have k10 := uk 10 (by decide)
    have k11 := uk 11 (by decide)
    simp at k8 k9 k10 k11
    hstep (i52e h) [upc, load]
    hstep (i530 h) [u2]
    hstep (i532 h) [u13, um, w0, w1, w2, w3, hl.bx]
    exact .done ⟨⟨rfl, uit, by simp [h13], keep_of (by simp) (by simp [k8.2]) (by simp) (by simp) (by simp [k8.1])
      (by simp [k9.1]) (by simp [k10.1]) (by simp [k11.1])⟩, by simpa using hab, hf⟩
  have b32 : ∀ (a : Byte) (n : Nat), n < 256 → (a.setWidth 32 = BitVec.ofNat 32 n ↔ a = BitVec.ofNat 8 n) := by
    intro a n hn
    rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := a.isLt; omega
  have at_ : ∀ i ≤ bs.length, ∀ (t : State) (st : Bool), t.load (cfg flash) st .b (BitVec.ofNat 32 (p + i)) =
      .ok ((t.mem (BitVec.ofNat 32 (p + i))).setWidth 32, t) := fun i hi t st => ldb (by omega) (by omega) t st
  have a0 := at_ 0 (by omega)
  simp only [Nat.add_zero] at a0
  hstep (i50c h) []
  match bs, hb, at_, hD with
  | [], hb, _, hD =>
    have z := hb.zero
    simp only [List.length_nil, Nat.add_zero] at z
    hstep (i50e h) [h0, a0, z]
    hstep (i510 h) []
    hstep (i512 h) []
    hstep (i514 h) [Cond.holds, subFlags]
    refine fin _ 0#32 45#32 ?_ hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rfl
    · simp
    · simp
    · intro j hj; have := ne j hj; simp [this]
    · rfl
    · simp [h1, f0]
    · simp [h1]
    · rw [← hD]; simp
  | a :: w, hb, at_, hD =>
    have e0 := hb.bytes 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at e0
    have na : ¬ a.setWidth 32 = 0#32 := byte_ne_zero fun e => hb.nonzero (e ▸ List.mem_cons_self)
    hstep (i50e h) [h0, a0, e0]
    hstep (i510 h) []
    hstep (i512 h) []
    hstep (i514 h) [Cond.holds, subFlags, na]
    hstep (i516 h) [h0]
    hstep (i518 h) [h1, f0]
    hstep (i51a h) []
    by_cases ha : a = 45#8
    · subst ha
      have e45 : (45#8).setWidth 32 = 45#32 := rfl
      have a1 := at_ 1 (by simp)
      hstep (i51c h) [Cond.holds, subFlags]
      hstep (i51e h) [ad_add p 1]
      match w, hb, at_, hD, a1 with
      | [], hb, _, hD, a1 =>
        have z := hb.zero
        simp only [List.length_singleton] at z
        hstep (i520 h) [ad_add p 1, a1, z]
        hstep (i522 h) [h1]
        hstep (i524 h) []
        hstep (i526 h) []
        hstep (i528 h) [Cond.holds, subFlags]
        hstep (i52a h) [Cond.holds]
        refine fin _ 0#32 110#32 ?_ hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rfl
        · simp
        · simp
        · intro j hj; have := ne j hj; simp [this]
        · rfl
        · simp [h1, f1]
        · simp [h1]
        · rw [← hD]; simp
      | b :: w, hb, at_, hD, a1 =>
        have e1 := hb.bytes 1 (by simp)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at e1
        have nb : ¬ b.setWidth 32 = 0#32 := byte_ne_zero fun e => hb.nonzero (e ▸ .tail _ List.mem_cons_self)
        hstep (i520 h) [ad_add p 1, a1, e1]
        hstep (i522 h) [h1]
        hstep (i524 h) []
        hstep (i526 h) []
        hstep (i528 h) [Cond.holds, subFlags, nb]
        hstep (i518 h) [f1]
        hstep (i51a h) []
        by_cases hbn : b = 110#8
        · subst hbn
          have a2 := at_ 2 (by simp)
          hstep (i51c h) [Cond.holds, subFlags]
          hstep (i51e h) [ad_add, Nat.add_assoc]
          match w, hb, hD, a2 with
          | [], hb, hD, a2 =>
            have z := hb.zero
            simp only [List.length_cons, List.length_nil] at z
            hstep (i520 h) [ad_add, a2, z, Nat.add_assoc]
            hstep (i522 h) []
            hstep (i524 h) []
            hstep (i526 h) []
            hstep (i528 h) [Cond.holds, subFlags]
            hstep (i52a h) [Cond.holds]
            refine fin _ 0#32 0#32 ?_ hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rfl
            · simp
            · simp
            · intro j hj; have := ne j hj; simp [this]
            · rfl
            · simp [h1, f2]
            · simp [h1]
            · rw [← hD]; simp
          | c :: w, hb, hD, a2 =>
            have e2 := hb.bytes 2 (by simp)
            simp only [List.getElem_cons_succ, List.getElem_cons_zero] at e2
            have nc : ¬ c.setWidth 32 = 0#32 :=
              byte_ne_zero fun e => hb.nonzero (e ▸ .tail _ (.tail _ List.mem_cons_self))
            hstep (i520 h) [ad_add, a2, e2, Nat.add_assoc]
            hstep (i522 h) []
            hstep (i524 h) []
            hstep (i526 h) []
            hstep (i528 h) [Cond.holds, subFlags, nc]
            hstep (i518 h) [f2]
            hstep (i51a h) []
            hstep (i51c h) [Cond.holds, subFlags, nc]
            hstep (i52c h) []
            refine fin _ (c.setWidth 32) 0#32 ?_ hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rfl
            · simp
            · simp
            · intro j hj; have := ne j hj; simp [this]
            · rfl
            · simp [h1, f2]
            · simp [h1]
            · rw [← hD]
              constructor
              · intro e; exact absurd (sub_eq e) nc
              · intro e; injection e with _ e; injection e with _ e; cases e
        · have hne' : ¬ b.setWidth 32 - 110#32 = 0#32 := fun e => hbn ((b32 b 110 (by decide)).mp (sub_eq e))
          hstep (i51c h) [Cond.holds, subFlags, hne']
          hstep (i52c h) []
          refine fin _ (b.setWidth 32) 110#32 ?_ hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · rfl
          · simp
          · simp
          · intro j hj; have := ne j hj; simp [this]
          · rfl
          · simp [h1, f1]
          · simp [h1]
          · rw [← hD]
            constructor
            · intro e; exact absurd e hne'
            · intro e; injection e with _ e; injection e with e; exact absurd e hbn
    · have hne : ¬ a.setWidth 32 = 45#32 := fun e => ha ((b32 a 45 (by decide)).mp e)
      have hne' : ¬ a.setWidth 32 - 45#32 = 0#32 := fun e => hne (sub_eq e)
      hstep (i51c h) [Cond.holds, subFlags, hne']
      hstep (i52c h) []
      refine fin _ (a.setWidth 32) 45#32 ?_ hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rfl
      · simp
      · simp
      · intro j hj; have := ne j hj; simp [this]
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
theorem fshut (hl : Link l) (hpc : s.pc = 0x0000014c#32) (hit : s.it = 0) (h13 : s.r 13 = 0x2000FFD8#32)
    (h14 : s.r 14 = l) :
    Reach (cfg flash) s fun t => Returned l s t ∧ t.r 0 = 0#32 ∧ Frame [(0x2000FF00, 0x2000FFD8)] s.mem t.mem := by
  hstep (i14c h) [hpc, h13]
  hstep (i14e h) []
  hstep (i150 h) []
  hstep (i152 h) []
  hstep (i154 h) []
  refine Reach.seq (fflush h (l := 0x159#32) (by decide) rfl hit (by simp)) ?_
  rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
  obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
  simp at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
  hstep (i158 h) [t1]
  hstep (i15a h) []
  refine Reach.seq (ferror h (l := 0x15f#32) (by decide) rfl t2 (by simp)) ?_
  rintro u ⟨⟨u1, u2, u3, u4⟩, u5, u6⟩
  obtain ⟨j4, j5, j6, j7, j8, j9, j10, j11⟩ := each u4
  simp [k4, k5, k6, k7, k8, k9, k10, k11, t3] at u1 u3 j4 j5 j6 j7 j8 j9 j10 j11
  hstep (i15e h) [u1, u5]
  hstep (i160 h) [Cond.holds, subFlags]
  hstep (i172 h) []
  hstep (i174 h) []
  refine Reach.seq (fclose h (l := 0x179#32) (by decide) rfl u2 (by simp)) ?_
  rintro v ⟨⟨v1, v2, v3, v4⟩, v5, v6⟩
  obtain ⟨m4, m5, m6, m7, m8, m9, m10, m11⟩ := each v4
  simp [j4, j5, j6, j7, j8, j9, j10, j11, u3] at v1 v3 m4 m5 m6 m7 m8 m9 m10 m11
  have hm : v.mem = t.mem := v6.trans u6
  rw [t6] at hm
  hstep (i178 h) [v1, v5]
  hstep (i17a h) [Cond.holds, subFlags]
  hstep (i188 h) []
  hstep (i18a h) [v3, hm, h14, hl.bx]
  refine .done ⟨⟨rfl, v2, by simp [h13], ?_⟩, by simp, by frames⟩
  exact keep_of (by simp) (by simp) (by simp [m6]) (by simp) (by simp [m8]) (by simp [m9])
    (by simp [m10]) (by simp [m11])

end
end EchoV6m
