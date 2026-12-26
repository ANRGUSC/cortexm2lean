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

end
end EchoV6m
