import echo.FunctionsV6m
/-! `main` of `echo`, ARMv6-M image. -/
namespace EchoV6m
open CortexM.Machine Echo

variable {flash : Mem} {s s₀ : State} {l : Word} {p sp i : Nat} {bs o : List Byte}

section
variable (h : Holds flash image)
include h

/-- The loop over the words. `w` is the word that R1 points to, `ws` are the ones after it. -/
theorem words : ∀ (ws : List (List Byte)) (w : List Byte) (p q : Nat) (o : List Byte) (first : Bool) (s : State),
    s.pc = 0x0000007c#32 → s.it = 0 → s.r 1 = BitVec.ofNat 32 p → s.r 5 = 0x20000000#32 →
    s.r 6 = BitVec.ofNat 32 q → s.r 13 = 0x2000FFD8#32 → 0x20020008 ≤ p → p + w.length < 0x20021000 →
    Str s.mem p w → Args s.mem q ws → 0x20000030 ≤ q → q + 4 * ws.length + 4 ≤ 0x20000054 → q % 4 = 0 →
    s.mem.read .b 0x2000002C#32 = (if first then 0#32 else 1#32) → o.length + w.length + 1 + total ws ≤ 4096 →
    Stdout s.mem → Out s.mem o →
    Reach (cfg flash) s fun t => t.pc = 0x00000088#32 ∧ t.it = 0 ∧ t.r 13 = 0x2000FFD8#32 ∧
      (∀ j : Reg, 4 ≤ j.val → j.val ≤ 11 → j ≠ 6 → t.r j = s.r j) ∧
      Out t.mem (o ++ (if first then [] else [32#8]) ++ w ++ tails ws) ∧
      Frame (wordRange 0x2000FFD8) s.mem t.mem := by
  intro ws
  induction ws with
  | nil =>
    intro w p q o first s hpc hit h1 h5 h6 h13 hp hp' hw hargs hq hq' hq4 hfl ho hs hout
    simp only [Args] at hargs
    simp only [total] at ho
    simp only [List.length_nil] at hq'
    hstep (i07c h) [hpc, h5]
    hstep (i07e h) []
    refine Reach.seq (putword h (l := 0x83#32) (p := p) (bs := w) (o := o) (first := first) (by decide) rfl hit
      (by simp) (by simp [h1]) (by simp [h13]) (by simp) hp hp' hw hfl (by omega) hs hout) ?_
    rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7⟩
    have hc : Clear (wordRange 0x2000FFD8) := by simp [Clear, wordRange, touched, outRange]
    have hld := ldw (p := .v6m) (flash := flash) (a := q) (by omega) (by omega) hq4
    have hrd := read_word_ad (q := q) t7 (by omega) fun r hr => by have := (hc r hr).1; omega
    obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
    simp [h5, h6, h13] at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
    hstep (i082 h) [t1, k6, hld, hrd, hargs, ad_add]
    hstep (i084 h) []
    hstep (i086 h) [Cond.holds, subFlags]
    refine .done ⟨rfl, t2, by simp [t3], ?_, by simpa [tails] using t5, t7⟩
    intro j a b h6
    have h1 : j ≠ 1 := by rintro rfl; exact absurd a (by decide)
    have h0 : j ≠ 0 := by rintro rfl; exact absurd a (by decide)
    have h14 : j ≠ 14 := by rintro rfl; exact absurd b (by decide)
    have := t4 j a b
    simpa [h0, h1, h6, h14] using this
  | cons w' ws ih =>
    intro w p q o first s hpc hit h1 h5 h6 h13 hp hp' hw hargs hq hq' hq4 hfl ho hs hout
    obtain ⟨⟨p', a1, a2, a3, a4⟩, a5⟩ := hargs
    simp only [total] at ho
    simp only [List.length_cons] at hq'
    hstep (i07c h) [hpc, h5]
    hstep (i07e h) []
    refine Reach.seq (putword h (l := 0x83#32) (p := p) (bs := w) (o := o) (first := first) (by decide) rfl hit
      (by simp) (by simp [h1]) (by simp [h13]) (by simp) hp hp' hw hfl (by omega) hs hout) ?_
    rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7⟩
    have hc : Clear (wordRange 0x2000FFD8) := by simp [Clear, wordRange, touched, outRange]
    have hld := ldw (p := .v6m) (flash := flash) (a := q) (by omega) (by omega) hq4
    have hrd := read_word_ad (q := q) t7 (by omega) fun r hr => by have := (hc r hr).1; omega
    have hnz := ad_ne_zero (n := p') (by omega) (by omega)
    obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
    simp [h5, h6, h13] at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
    hstep (i082 h) [t1, k6, hld, hrd, a1, ad_add]
    hstep (i084 h) []
    hstep (i086 h) [Cond.holds, subFlags, hnz]
    refine Reach.seq (ih w' p' (q + 4) _ false _ rfl t2 (by simp) (by simp [k5]) (by simp) (by simp [t3]) a2 a3
      (a4.frame t7 (by omega) fun i hi r hr => by have := (hc r hr).2; omega)
      (a5.frame t7 hc (by omega) (by omega)) (by omega) (by omega) (by omega) t6 ?_ ((t7.word (by decide)).trans hs) t5) ?_
    · cases first <;> simp <;> omega
    rintro u ⟨u1, u2, u3, u4, u5, u6⟩
    refine .done ⟨u1, u2, u3, ?_, ?_, t7.trans u6⟩
    · intro j a b h6
      rw [u4 j a b h6]
      have h1 : j ≠ 1 := by rintro rfl; exact absurd a (by decide)
      have h0 : j ≠ 0 := by rintro rfl; exact absurd a (by decide)
      have h14 : j ≠ 14 := by rintro rfl; exact absurd b (by decide)
      have := t4 j a b
      simpa [h0, h1, h6, h14] using this
    · simpa [tails] using u5

/-- What `main` changes: the name for error messages, the flag of `putword`, output and stack. -/
def mainRange : List (Nat × Nat) := (0x20000028, 0x2000002D) :: touched 0x2000FF00 0x2000FFF8

omit h in
theorem toMain {m m' : Mem} (hf : Frame (wordRange 0x2000FFD8) m m') : Frame mainRange m m' := by
  refine hf.mono fun a ha => ?_
  simp only [wordRange, mainRange, touched, In] at ha ⊢
  rcases ha with x | x | x
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact .inr (.inr x)

/-- The caller's registers in the frame of `main`. -/
structure Saved (l : Word) (s : State) (m : Mem) : Prop where
  r4 : m.read .w 0x2000FFDC#32 = s.r 4
  r5 : m.read .w 0x2000FFE0#32 = s.r 5
  r6 : m.read .w 0x2000FFE4#32 = s.r 6
  r7 : m.read .w 0x2000FFE8#32 = s.r 7
  lr : m.read .w 0x2000FFEC#32 = l

omit h in
theorem Saved.frame {R} {m m' : Mem} (hs : Saved l s m) (hf : Frame R m m')
    (hR : ∀ r ∈ R, r.2 ≤ 0x2000FFDC ∨ 0x2000FFF0 ≤ r.1) : Saved l s m' := by
  have k : ∀ q, 0x2000FFDC ≤ q → q ≤ 0x2000FFEC → m'.read .w (BitVec.ofNat 32 q) = m.read .w (BitVec.ofNat 32 q) :=
    fun q h1 h2 => read_word_ad hf (by omega) fun r hr => by have := hR r hr; omega
  exact ⟨(k 0x2000FFDC (by decide) (by decide)).trans hs.r4,
    (k 0x2000FFE0 (by decide) (by decide)).trans hs.r5, (k 0x2000FFE4 (by decide) (by decide)).trans hs.r6,
    (k 0x2000FFE8 (by decide) (by decide)).trans hs.r7, (k 0x2000FFEC (by decide) (by decide)).trans hs.lr⟩

/-- What `main` achieves, seen from the state `s` at its entry. -/
def Ends (l : Word) (s : State) (out : List Byte) (t : State) : Prop :=
  Returned l s t ∧ t.r 0 = 0#32 ∧ Out t.mem out ∧ Frame mainRange s.mem t.mem

/-- The end of `main`. -/
theorem main_end {u : State} (hl : Link l) (h13 : s.r 13 = 0x2000FFF0#32) (hpc : u.pc = 0x00000092#32) (hit : u.it = 0)
    (hsp : u.r 13 = 0x2000FFD8#32) (hk : ∀ j : Reg, 8 ≤ j.val → j.val ≤ 11 → u.r j = s.r j)
    (hsv : Saved l s u.mem) (hout : Out u.mem o) (ho : o.length ≤ 4096) (hf : Frame mainRange s.mem u.mem) :
    Reach (cfg flash) u (Ends l s o) := by
  have c0 : flash.read .w 0xa8#32 = 0x20000000#32 := by pword h
  have c1 : flash.read .w 0xac#32 = 0x574#32 := by pword h
  have k8 := hk 8 (by decide) (by decide)
  have k9 := hk 9 (by decide) (by decide); have k10 := hk 10 (by decide) (by decide)
  have k11 := hk 11 (by decide) (by decide)
  hstep (i092 h) [hpc, c0]
  hstep (i094 h) [c1]
  hstep (i096 h) []
  refine Reach.seq (fshut h (l := 0x9b#32) (by decide) rfl hit (by simp [hsp]) (by simp)) ?_
  rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
  obtain ⟨m4, m5, m6, m7, m8, m9, m10, m11⟩ := each t4
  simp [k8, k9, k10, k11, hsp] at t1 t3 m8 m9 m10 m11
  have hsv := hsv.frame t6 (by simp)
  hstep (i09a h) [t1, t3]
  hstep (i09c h) [hsv.r4, hsv.r5, hsv.r6, hsv.r7, hsv.lr, hl.bx]
  exact .done ⟨⟨rfl, t2, by simp [h13], keep_of (by simp) (by simp) (by simp) (by simp) (by simp [m8]) (by simp [m9])
    (by simp [m10]) (by simp [m11])⟩, by simp [t5],
    hout.frame t6 ho (by simp), hf.trans ((t6.stack.grow (Nat.le_refl _) (by decide)).mono fun _ => .inr)⟩

/-- The newline, and the end. -/
theorem main_newline {u : State} (hl : Link l) (h13 : s.r 13 = 0x2000FFF0#32) (hpc : u.pc = 0x0000008c#32) (hit : u.it = 0)
    (hsp : u.r 13 = 0x2000FFD8#32) (hk : ∀ j : Reg, 8 ≤ j.val → j.val ≤ 11 → u.r j = s.r j)
    (hsv : Saved l s u.mem) (hout : Out u.mem o) (ho : o.length + 1 ≤ 4096) (hs : Stdout u.mem)
    (hf : Frame mainRange s.mem u.mem) : Reach (cfg flash) u (Ends l s (o ++ [10#8])) := by
  hstep (i08c h) [hpc]
  hstep (i08e h) []
  refine Reach.seq (putchar h (l := 0x93#32) (b := 10#8) (o := o) (by decide) rfl hit (by simp) (by simp [hsp]) (by simp)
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

/-- `main` with the array of pointers in R1. -/
theorem main_ {name : List Byte} {args : List (List Byte)} (hl : Link l) (hpc : s.pc = 0x00000040#32) (hit : s.it = 0)
    (h1 : s.r 1 = 0x20000030#32) (h13 : s.r 13 = 0x2000FFF0#32) (h14 : s.r 14 = l)
    (hargs : Args s.mem 0x20000030 (name :: args)) (hn : args.length ≤ 7) (ho : total args + 1 ≤ 4096)
    (hs : Stdout s.mem) (hfl : s.mem.read .b 0x2000002C#32 = 0#32) (hout : Out s.mem []) :
    Reach (cfg flash) s (Ends l s (echo args)) := by
  have c0 : flash.read .w 0xa0#32 = 0x20000028#32 := by pword h
  have c1 : flash.read .w 0xa4#32 = 0x597#32 := by pword h
  have c2 : flash.read .w 0xa8#32 = 0x20000000#32 := by pword h
  obtain ⟨⟨p0, a1, a2, a3, a4⟩, a5⟩ := hargs
  have hz := ad_ne_zero (n := p0) (by omega) (by omega)
  have hge : 1#32 ≤ BitVec.ofNat 32 p0 := by
    rw [BitVec.le_def, toNat_ad (by omega)]; simp; omega
  have hsub : BitVec.ofNat 32 p0 - (BitVec.ofNat 32 p0 - 1#32) = 1#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_sub, toNat_ad (by omega)]; simp; omega
  -- up to the test of argv[1]
  have start : ∀ v, s.mem.read .w 0x20000034#32 = v → Reach (cfg flash) s fun u => u.pc = 0x00000056#32 ∧ u.it = 0 ∧
      u.r 0 = v ∧ u.r 5 = 0x20000030#32 ∧ u.r 6 = 4#32 ∧ u.r 13 = 0x2000FFD8#32 ∧
      (∀ j : Reg, 8 ≤ j.val → j.val ≤ 11 → u.r j = s.r j) ∧ Saved l s u.mem ∧
      Frame [(0x20000028, 0x2000002C), (0x2000FF00, 0x2000FFF8)] s.mem u.mem := by
    intro v hv
    hstep (i040 h) [hpc, h13]
    hstep (i042 h) []
    hstep (i044 h) []
    hstep (i046 h) [h1]
    hstep (i048 h) [h1, a1]
    hstep (i04a h) [c0]
    hstep (i04c h) []
    hstep (i04e h) [subFlags, hge]
    hstep (i050 h) [hsub]
    hstep (i052 h) []
    hstep (i054 h) [hv]
    refine .done ⟨rfl, hit, by simp, by simp, by simp, by simp, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, by frames⟩
    · intro j a b
      have : j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by
        rcases j with ⟨j, hj⟩; simp only [Fin.ext_iff] at *; omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    all_goals simp (disch := decide) [read_write_disj, Size.trunc, h14]
  have hc : Clear [(0x20000028, 0x2000002C), (0x2000FF00, 0x2000FFF8)] := by simp [Clear]
  have hc2 : Clear [(0x2000FF00, 0x2000FFDC)] := by simp [Clear]
  have hm : ∀ {m m' : Mem}, Frame [(0x20000028, 0x2000002C), (0x2000FF00, 0x2000FFF8)] m m' → Frame mainRange m m' :=
    fun hf => hf.mono fun a ha => by
      simp only [mainRange, touched, In] at ha ⊢
      rcases ha with x | x | x
      · exact .inl (by omega)
      · exact .inr (.inl x)
      · exact x.elim
  cases args with
  | nil =>
    simp only [Args] at a5
    refine Reach.seq (start 0#32 a5) ?_
    rintro u ⟨u1, u2, u0, u5, u6, u13, uk, us, uf⟩
    hstep (i056 h) [u1, u0]
    hstep (i058 h) [Cond.holds, subFlags]
    refine main_newline h (o := []) hl h13 ?_ u2 u13 uk us
      (hout.frame uf (by simp) (by simp)) (by simp) ((uf.word (by decide)).trans hs) (hm uf)
    rfl
  | cons a as =>
    obtain ⟨⟨p, b1, b2, b3, b4⟩, b5⟩ := a5
    simp only [List.length_cons] at hn
    simp only [total] at ho
    have hpz := ad_ne_zero (n := p) (by omega) (by omega)
    refine Reach.seq (start _ b1) ?_
    rintro u ⟨u1, u2, u0, u5, u6, u13, uk, us, uf⟩
    hstep (i056 h) [u1, u0]
    hstep (i058 h) [Cond.holds, subFlags, hpz]
    hstep (i05a h) [u5, u6]
    hstep (i05c h) [u13]
    hstep (i05e h) [c1]
    hstep (i060 h) []
    have uf1 : Frame [(0x2000FF00, 0x2000FFDC)] u.mem (Mem.write u.mem .w 0x2000ffd8#32 0x20000034#32) := by frames
    refine Reach.seq (strcmp_n h (l := 0x65#32) (p := p) (bs := a) (by decide) rfl u2 (by simp [u0]) (by simp)
      (by simp [u13]) (by simp) (by omega) (by omega)
      ((b4.frame uf (by omega) fun i hi r hr => by have := (hc r hr).2; omega).frame uf1 (by omega)
        fun i hi r hr => by have := (hc2 r hr).2; omega)) ?_
    rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6⟩
    have t6 : Frame [(0x2000FF00, 0x2000FFD8)] (Mem.write u.mem .w 0x2000ffd8#32 0x20000034#32) t.mem := t6
    have loc : t.mem.read .w 0x2000FFD8#32 = 0x20000034#32 := (t6.word (by decide)).trans (by simp [Size.trunc])
    have tf : Frame [(0x2000FF00, 0x2000FFDC)] u.mem t.mem := uf1.trans (t6.mono fun a ha => by
      simp only [In, or_false] at ha ⊢; omega)
    have b5' := (b5.frame uf hc (by omega) (by omega)).frame tf hc2 (by omega) (by omega)
    have b4' := (b4.frame uf (by omega) fun i hi r hr => by have := (hc r hr).2; omega).frame tf (by omega)
        fun i hi r hr => by have := (hc2 r hr).2; omega
    have b1' := (tf.word (p := 0x20000034#32) (by decide)).trans ((uf.word (p := 0x20000034#32) (by decide)).trans b1)
    have hs' : Stdout t.mem := (tf.word (by decide)).trans ((uf.word (by decide)).trans hs)
    have hout' := (hout.frame uf (by simp) (by simp)).frame tf (by simp) (by simp)
    have hfl' : t.mem.read .b 0x2000002C#32 = 0#32 := (tf.read (by decide)).trans ((uf.read (by decide)).trans hfl)
    have us' : Saved l s t.mem := us.frame tf (by simp)
    have tm : Frame mainRange s.mem t.mem := (hm uf).trans ((tf.stack.grow (Nat.le_refl _) (by decide)).mono fun _ => .inr)
    obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
    simp [u5, u6, u13] at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
    have kk : ∀ j : Reg, 8 ≤ j.val → j.val ≤ 11 → t.r j = s.r j := by
      intro j a b
      rw [← uk j a b]
      have h0 : j ≠ 0 := by rintro rfl; exact absurd a (by decide)
      have h1 : j ≠ 1 := by rintro rfl; exact absurd a (by decide)
      have h14 : j ≠ 14 := by rintro rfl; exact absurd b (by decide)
      simpa [h0, h1, h14] using t4 j (by omega) b
    hstep (i064 h) [t1]
    by_cases ha : a = [45#8, 110#8]
    · have hr := t5.mpr ha
      have e : echo (a :: as) = join as := by simp only [echo]; rw [ite_eq_left ha]
      rw [e]
      hstep (i066 h) [hr, subFlags]
      hstep (i068 h) [hr]
      hstep (i06a h) []
      hstep (i06c h) [t3, loc]
      cases as with
      | nil =>
        have b5' : t.mem.read .w 0x20000038#32 = 0#32 := b5'
        hstep (i06e h) [b5']
        hstep (i070 h) []
        hstep (i072 h) [Cond.holds, subFlags]
        hstep (i088 h) [hr]
        hstep (i08a h) [Cond.holds, subFlags]
        refine main_end h hl h13 ?_ t2 (by simp [t3]) ?_ us' hout' (by simp [join]) tm
        · rfl
        · intro j a b
          rw [← kk j a b]
          have h0 : j ≠ 0 := by rintro rfl; exact absurd a (by decide)
          have h1 : j ≠ 1 := by rintro rfl; exact absurd a (by decide)
          have h4 : j ≠ 4 := by rintro rfl; exact absurd a (by decide)
          simp [h0, h1, h4]
      | cons b bs =>
        obtain ⟨⟨p', d1, d2, d3, d4⟩, d5⟩ := b5'
        have d1 : t.mem.read .w 0x20000038#32 = BitVec.ofNat 32 p' := d1
        have hpz' := ad_ne_zero (n := p') (by omega) (by omega)
        simp only [total] at ho
        simp only [List.length_cons] at hn
        hstep (i06e h) [d1]
        hstep (i070 h) []
        hstep (i072 h) [Cond.holds, subFlags, hpz']
        hstep (i074 h) [k6]
        hstep (i076 h) [k5]
        hstep (i078 h) []
        hstep (i07a h) [c2]
        refine Reach.seq (words h bs b p' 0x2000003C [] true _ rfl t2 (by simp) (by simp) (by simp) (by simp [t3]) d2 d3
          d4 d5 (by decide) (by omega) (by decide)
          hfl' (by simp; omega) hs' hout') ?_
        rintro v ⟨v1, v2, v3, v4, v5, v6⟩
        have v8 := v4 4 (by decide) (by decide) (by decide)
        simp at v5 v6 v8
        hstep (i088 h) [v1, v8, hr]
        hstep (i08a h) [Cond.holds, subFlags]
        have hlen := tails_length bs
        refine main_end h hl h13 ?_ v2 v3 ?_ (us'.frame v6 (by simp [wordRange, touched, outRange])) v5
          (by simp [join]; omega) (tm.trans (toMain v6))
        · rfl
        · intro j a b
          rw [← kk j a b]
          have h0 : j ≠ 0 := by rintro rfl; exact absurd a (by decide)
          have h1 : j ≠ 1 := by rintro rfl; exact absurd a (by decide)
          have h4 : j ≠ 4 := by rintro rfl; exact absurd a (by decide)
          have h5 : j ≠ 5 := by rintro rfl; exact absurd a (by decide)
          have h6 : j ≠ 6 := by rintro rfl; exact absurd a (by decide)
          simpa [h0, h1, h4, h5, h6] using v4 j (by omega) b h6
    · have hr : ¬ t.r 0 = 0#32 := fun e => ha (t5.mp e)
      have hle : ¬ t.r 0 ≤ 0#32 := fun e => hr (by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.le_def] at e; simpa using e)
      have hneg : - t.r 0 + t.r 0 = 0#32 := BitVec.add_left_neg _
      hstep (i066 h) [subFlags, hle]
      hstep (i068 h) [hneg]
      hstep (i06a h) []
      hstep (i06c h) [t3, loc]
      hstep (i06e h) [b1']
      hstep (i070 h) []
      hstep (i072 h) [Cond.holds, subFlags, hpz]
      hstep (i074 h) [k6]
      hstep (i076 h) [k5]
      hstep (i078 h) []
      hstep (i07a h) [c2]
      refine Reach.seq (words h as a p 0x20000038 [] true _ rfl t2 (by simp) (by simp) (by simp) (by simp [t3]) b2 b3
        b4' b5' (by decide) (by omega) (by decide) hfl' (by simp; omega) hs' hout') ?_
      rintro v ⟨v1, v2, v3, v4, v5, v6⟩
      have v8 := v4 4 (by decide) (by decide) (by decide)
      simp at v5 v6 v8
      hstep (i088 h) [v1, v8]
      hstep (i08a h) [Cond.holds, subFlags, hr]
      have e : echo (a :: as) = a ++ tails as ++ [10#8] := by simp only [echo]; rw [ite_eq_right ha]; rfl
      rw [e]
      have hlen := tails_length as
      refine main_newline h hl h13 ?_ v2 v3 ?_ (us'.frame v6 (by simp [wordRange, touched, outRange])) v5
        (by simp; omega) ((v6.word (by decide)).trans hs') (tm.trans (toMain v6))
      · rfl
      · intro j a b
        rw [← kk j a b]
        have h0 : j ≠ 0 := by rintro rfl; exact absurd a (by decide)
        have h1 : j ≠ 1 := by rintro rfl; exact absurd a (by decide)
        have h4 : j ≠ 4 := by rintro rfl; exact absurd a (by decide)
        have h5 : j ≠ 5 := by rintro rfl; exact absurd a (by decide)
        have h6 : j ≠ 6 := by rintro rfl; exact absurd a (by decide)
        simpa [h0, h1, h4, h5, h6] using v4 j (by omega) b h6

end
end EchoV6m
