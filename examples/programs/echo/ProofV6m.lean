import echo.MainV6m
/-! `echo` from reset, ARMv6-M image. -/
namespace EchoV6m
open CortexM.Machine Echo

variable {flash : Mem} {s s₀ : State} {l : Word} {p sp i : Nat} {bs o : List Byte}

section
variable (h : Holds flash image)
include h

/-! ### `reset` -/

/-- Skipping a string: R2 goes one byte beyond its zero. -/
theorem skip (hp : 0x20000000 ≤ p) (hq : p + bs.length < 0x20400000) :
    ∀ k i s, i + k = bs.length → Str s.mem p bs → s.pc = 0x0000024c#32 → s.it = 0 → s.r 2 = BitVec.ofNat 32 (p + i) →
      Reach (cfg flash) s fun t => t.pc = 0x00000254#32 ∧ t.it = 0 ∧ t.r 2 = BitVec.ofNat 32 (p + bs.length + 1) ∧
        (∀ j : Reg, j ≠ 2 → j ≠ 5 → t.r j = s.r j) ∧ t.mem = s.mem := by
  intro k
  induction k with
  | zero =>
    intro i s hi hm hpc hit h3
    have hi : i = bs.length := by omega
    subst hi
    have a := ldb (p := .v6m) (flash := flash) (a := p + bs.length) (by omega) (by omega)
    hstep (i24c h) [hpc, h3, a, hm.zero]
    hstep (i24e h) [h3, ad_add]
    hstep (i250 h) []
    hstep (i252 h) [Cond.holds, subFlags]
    exact .done ⟨rfl, hit, by simp, fun j a b => by simp [a, b], rfl⟩
  | succ k ih =>
    intro i s hi hm hpc hit h3
    have a := ldb (p := .v6m) (flash := flash) (a := p + i) (by omega) (by omega)
    have hb := hm.bytes i (by omega)
    have hz : ¬ bs[i].setWidth 32 = 0#32 := byte_ne_zero fun e => hm.nonzero (e ▸ List.getElem_mem _)
    hstep (i24c h) [hpc, h3, a, hb]
    hstep (i24e h) [h3, ad_add]
    hstep (i250 h) []
    hstep (i252 h) [Cond.holds, subFlags, hz]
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
    s.pc = 0x00000248#32 → s.it = 0 → s.r 0 = BitVec.ofNat 32 n → s.r 3 = 0x20000030#32 → s.r 1 = BitVec.ofNat 32 i →
    s.r 2 = BitVec.ofNat 32 p →
    Reach (cfg flash) s fun t => t.pc = 0x0000025a#32 ∧ t.it = 0 ∧
      (∀ j : Reg, j ≠ 1 → j ≠ 2 → j ≠ 5 → t.r j = s.r j) ∧ Ptrs t.mem (0x20000030 + 4 * i) (w :: ws) ∧
      Frame [(0x20000030 + 4 * i, 0x20000054)] s.mem t.mem := by
  intro ws
  induction ws with
  | nil =>
    intro w p i s hi hl hp hq hpc hit h0 h1 h2 h3
    simp only [List.length_nil] at hi
    simp only [total] at hq
    have b := stw (p := .v6m) (flash := flash) (a := 0x20000030 + 4 * i) (by omega) (by omega) (by omega)
    have hs := slot i (by omega)
    have hf : Frame [(0x20000030 + 4 * i, 0x20000054)] s.mem
        (Mem.write s.mem .w (BitVec.ofNat 32 (0x20000030 + 4 * i)) (BitVec.ofNat 32 p)) := by
      refine Frame.write .refl fun a ha => ?_
      simp only [Size.bytes, BitVec.toNat_sub, toNat_ad (show 0x20000030 + 4 * i < 2 ^ 32 by omega)] at ha
      have := a.isLt; simp only [In]; omega
    have hstr := hl.1.frame hf (by omega) (by intro i hi; simp; omega)
    hstep (i248 h) [hpc, h2]
    hstep (i24a h) [h1, hs, b, h3]
    refine Reach.seq (skip h (p := p) (bs := w) (by omega) (by omega) w.length 0 _ (by omega) ?_ rfl hit (by simp [h3])) ?_
    · exact hstr
    rintro t ⟨t1, t2, t3, t4, t5⟩
    have r0 := t4 0 (by decide) (by decide)
    have r2 := t4 1 (by decide) (by decide)
    simp [h0, h2] at r0 r2
    have e : i + 1 = n := by omega
    hstep (i254 h) [t1, r2, ad_add]
    hstep (i256 h) [r0, e]
    hstep (i258 h) [Cond.holds, subFlags]
    refine .done ⟨rfl, t2, fun j a b c => ?_, ⟨⟨p, ?_, hp, by omega, ?_⟩, trivial⟩, ?_⟩
    · have := t4 j b c; simpa [a, b, c] using this
    · simp only [t5]; rw [read_write_same]; rfl
    · simp only [t5]; exact hstr
    · simp only [t5]; exact hf
  | cons w' ws ih =>
    intro w p i s hi hl hp hq hpc hit h0 h1 h2 h3
    simp only [List.length_cons] at hi
    simp only [total] at hq
    have b := stw (p := .v6m) (flash := flash) (a := 0x20000030 + 4 * i) (by omega) (by omega) (by omega)
    have hs := slot i (by omega)
    have hf : Frame [(0x20000030 + 4 * i, 0x20000054)] s.mem
        (Mem.write s.mem .w (BitVec.ofNat 32 (0x20000030 + 4 * i)) (BitVec.ofNat 32 p)) := by
      refine Frame.write .refl fun a ha => ?_
      simp only [Size.bytes, BitVec.toNat_sub, toNat_ad (show 0x20000030 + 4 * i < 2 ^ 32 by omega)] at ha
      have := a.isLt; simp only [In]; omega
    have hstr := hl.1.frame hf (by omega) (by intro i hi; simp; omega)
    have hl2 := Layout.frame hf hl.2 (by omega) (by simp only [total]; omega) (by simp)
    hstep (i248 h) [hpc, h2]
    hstep (i24a h) [h1, hs, b, h3]
    refine Reach.seq (skip h (p := p) (bs := w) (by omega) (by omega) w.length 0 _ (by omega) ?_ rfl hit (by simp [h3])) ?_
    · exact hstr
    rintro t ⟨t1, t2, t3, t4, t5⟩
    have r0 := t4 0 (by decide) (by decide)
    have r1 := t4 3 (by decide) (by decide)
    have r2 := t4 1 (by decide) (by decide)
    simp [h0, h1, h2] at r0 r1 r2
    have hne : ¬ BitVec.ofNat 32 (i + 1) = BitVec.ofNat 32 n := fun e => by
      have := (ad_inj (by omega) (by omega)).mp e; omega
    have hne' : ¬ BitVec.ofNat 32 (i + 1) - BitVec.ofNat 32 n = 0#32 := fun e => hne (sub_eq e)
    hstep (i254 h) [t1, r2, ad_add]
    hstep (i256 h) [r0]
    hstep (i258 h) [Cond.holds, subFlags, hne, hne']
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
theorem copy_data (hpc : s.pc = 0x00000210#32) (hit : s.it = 0) (h13 : s.r 13 = 0x20010000#32) :
    Reach (cfg flash) s fun t => t.pc = 0x00000226#32 ∧ t.it = 0 ∧ t.r 0 = 0x20000028#32 ∧ t.r 13 = 0x2000FFF8#32 ∧
      Stdout t.mem ∧ Frame [(0x20000000, 0x20000028), (0x2000FF00, 0x20010000)] s.mem t.mem := by
  have w : flash.read .w 0x5b8#32 = 1#32 := by pword h
  have c0 : flash.read .w 0x270#32 = 0x20000000#32 := by pword h
  have c1 : flash.read .w 0x274#32 = 0x20000028#32 := by pword h
  have c2 : flash.read .w 0x278#32 = 0x5b8#32 := by pword h
  hstep (i210 h) [hpc, h13]
  hstep (i212 h) []
  hstep (i214 h) [c0]
  hstep (i216 h) [c1]
  hstep (i218 h) []
  hstep (i21a h) [Cond.holds, subFlags]
  hstep (i21c h) [c2]
  iterate 10
    hstep (i21e h) []
    hstep (i220 h) []
    hstep (i222 h) []
    hstep (i224 h) [Cond.holds, subFlags]
  refine .done ⟨rfl, hit, by simp, by simp, ?_, by frames⟩
  simp (disch := decide) [Stdout, read_write_disj, Size.trunc, w]

/-- `.bss` is cleared, and the output part of the mailbox. -/
theorem clear_bss (hpc : s.pc = 0x00000226#32) (hit : s.it = 0) (h0 : s.r 0 = 0x20000028#32) (hs : Stdout s.mem) :
    Reach (cfg flash) s fun t => t.pc = 0x0000023e#32 ∧ t.it = 0 ∧ t.r 13 = s.r 13 ∧ t.r 2 = 0x20020000#32 ∧
      t.r 4 = 0x20021000#32 ∧ t.r 1 = 0#32 ∧ Stdout t.mem ∧ t.mem.read .b 0x2000002C#32 = 0#32 ∧
      t.mem.read .w 0x20021008#32 = 0#32 ∧ t.mem.read .w 0x2002100C#32 = 0#32 ∧
      Frame [(0x20000028, 0x20000058), (0x20021000, 0x20021010)] s.mem t.mem := by
  have c0 : flash.read .w 0x27c#32 = 0x20000058#32 := by pword h
  have c1 : flash.read .w 0x280#32 = 0x20021000#32 := by pword h
  have c2 : flash.read .w 0x284#32 = 0x20020000#32 := by pword h
  hstep (i226 h) [hpc, c0]
  hstep (i228 h) [h0]
  hstep (i22a h) [Cond.holds, subFlags]
  iterate 12
    hstep (i22c h) []
    hstep (i22e h) [h0]
    hstep (i230 h) [Cond.holds]
    hstep (i228 h) []
    hstep (i22a h) [Cond.holds, subFlags]
  hstep (i232 h) [c1]
  hstep (i234 h) []
  hstep (i236 h) []
  hstep (i238 h) []
  hstep (i23a h) []
  hstep (i23c h) [c2]
  refine .done ⟨rfl, hit, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, by frames⟩
  · simpa (disch := decide) [Stdout, read_write_disj] using hs
  · rw [show Mem.read _ .b 0x2000002C#32 = Mem.read (Mem.write s.mem .w 0x2000002C#32 0#32) .b 0x2000002C#32 from ?_]
    · simp [Mem.read, Mem.write]
    · simp (disch := decide) [read_write_disj]
      simp [Mem.read, Mem.write]
  · simp (disch := decide) [read_write_disj, Size.trunc]
  · simp (disch := decide) [read_write_disj, Size.trunc]

/-- What `rt_main` changes. -/
def rtRange : List (Nat × Nat) := (0x20000028, 0x2000002D) :: touched 0x2000FF00 0x2000FFF8

/-- `rt_main` only calls `main`. -/
theorem rt_main {name : List Byte} {args : List (List Byte)} (hl : Link l) (hpc : s.pc = 0x000001c4#32) (hit : s.it = 0)
    (h1 : s.r 1 = 0x20000030#32) (h13 : s.r 13 = 0x2000FFF8#32) (h14 : s.r 14 = l)
    (hargs : Args s.mem 0x20000030 (name :: args)) (hn : args.length ≤ 7) (ho : total args + 1 ≤ 4096)
    (hs : Stdout s.mem) (hfl : s.mem.read .b 0x2000002C#32 = 0#32) (hout : Out s.mem []) :
    Reach (cfg flash) s fun t => Returned l s t ∧ t.r 0 = 0#32 ∧ Out t.mem (echo args) ∧ Frame rtRange s.mem t.mem := by
  hstep (i1c4 h) [hpc, h13]
  generalize hM : Mem.write _ .w 0x2000fff4#32 (s.r 14) = M
  have hf : Frame [(0x2000FFF0, 0x2000FFF8)] s.mem M := by subst hM; frames
  have w0 : M.read .w 0x2000FFF0#32 = s.r 7 := by subst hM; simp (disch := decide) [read_write_disj, Size.trunc]
  have w1 : M.read .w 0x2000FFF4#32 = l := by subst hM; simp (disch := decide) [read_write_disj, Size.trunc, h14]
  hstep (i1c6 h) []
  hstep (i1c8 h) []
  refine Reach.seq (main_ h (l := 0x1cd#32) (name := name) (args := args) (by decide) rfl hit (by simp [h1]) (by simp) (by simp)
    (hargs.frame hf (by simp [Clear]) (by decide) (by simp only [List.length_cons]; omega)) hn ho ((hf.word (by decide)).trans hs)
    ((hf.read (by decide)).trans hfl) (hout.frame hf (by simp) (by simp))) ?_
  rintro t ⟨⟨t1, t2, t3, t4⟩, t5, t6, t8⟩
  obtain ⟨k4, k5, k6, k7, k8, k9, k10, k11⟩ := each t4
  simp at t1 t3 k4 k5 k6 k7 k8 k9 k10 k11
  have v0 := (t8.word (p := 0x2000FFF0#32) (by decide)).trans w0
  have v1 := (t8.word (p := 0x2000FFF4#32) (by decide)).trans w1
  hstep (i1cc h) [t1, t3, v0, v1, hl.bx]
  exact .done ⟨⟨rfl, t2, by simp [h13], keep_of (by simp [k4]) (by simp [k5]) (by simp [k6]) (by simp) (by simp [k8])
    (by simp [k9]) (by simp [k10]) (by simp [k11])⟩, by simp [t5], t6,
    ((hf.stack.grow (lo' := 0x2000FF00) (by decide) (Nat.le_refl _)).mono fun _ => Or.inr).trans
      (t8.mono fun a ha => by
        simp only [mainRange, rtRange, touched, In] at ha ⊢
        rcases ha with x | x | x
        · exact .inl x
        · exact .inr (.inl (by omega))
        · exact .inr (.inr x))⟩

/-- What the program leaves in the mailbox when it is at rest: it is at a branch to itself, `done` is
1, the exit status 0, standard output is `out` and nothing is on standard error. -/
structure Final (flash : Mem) (out : List Byte) (t : State) : Prop where
  rest : step (cfg flash) t = .next t
  done : t.mem.read .w 0x20021000#32 = 1#32
  exit : t.mem.read .w 0x20021004#32 = 0#32
  out : Out t.mem out
  err : t.mem.read .w 0x2002100C#32 = 0#32

theorem run {name : List Byte} {args : List (List Byte)} (hpc : s.pc = 0x00000210#32) (hit : s.it = 0)
    (h13 : s.r 13 = 0x20010000#32) (hi : Input s.mem name args) (hn : args.length ≤ 7)
    (ht : total (name :: args) ≤ 256) : Reach (cfg flash) s (Final flash (echo args)) := by
  have e0 : flash.read .w 0x288#32 = 0x20000030#32 := by pword h
  have hn' : ¬ BitVec.ofNat 32 (args.length + 1) = 0#32 := ad_ne_zero (by omega) (by omega)
  refine Reach.seq (copy_data h hpc hit h13) ?_
  rintro a ⟨a1, a2, a3, a4, a5, a6⟩
  refine Reach.seq (clear_bss h a1 a2 a3 a5) ?_
  rintro b ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
  have hin := (b11.word (p := 0x20020000#32) (by decide)).trans ((a6.word (by decide)).trans hi.count)
  have hl := (hi.strings.frame a6 (by decide) (by omega) (by simp)).frame b11 (by decide) (by omega) (by simp)
  hstep (i23e h) [b1, b4, hin]
  hstep (i240 h) []
  hstep (i242 h) [Cond.holds, subFlags, hn']
  hstep (i244 h) [b4]
  hstep (i246 h) [e0]
  refine Reach.seq (build h (n := args.length + 1) (by omega) args name 0x20020008 0 _ (by omega) hl (by decide)
    (by omega) rfl b2 (by simp) (by simp) (by simp [b6]) (by simp)) ?_
  rintro c ⟨c1, c2, c3, c4, c5⟩
  have c5 : Frame [(0x20000030, 0x20000054)] b.mem c.mem := c5
  have r0 := c3 0 (by decide) (by decide) (by decide)
  have r5 := c3 4 (by decide) (by decide) (by decide)
  have r13 := c3 13 (by decide) (by decide) (by decide)
  simp [b3, a4, b5] at r0 r5 r13
  have hs := slot (args.length + 1) (by omega)
  have st := stw (p := .v6m) (flash := flash) (a := 0x20000030 + 4 * (args.length + 1)) (by omega) (by omega) (by omega)
  hstep (i25a h) [c1, r0]
  hstep (i25c h) [e0]
  hstep (i25e h) []
  hstep (i260 h) [hs, st]
  hstep (i262 h) []
  have hf : Frame [(0x20000030 + 4 * (args.length + 1), 0x20000054)] c.mem
      (Mem.write c.mem .w (BitVec.ofNat 32 (0x20000030 + 4 * (args.length + 1))) 0#32) := by
    refine Frame.write .refl fun a ha => ?_
    simp only [Size.bytes, BitVec.toNat_sub, toNat_ad (show 0x20000030 + 4 * (args.length + 1) < 2 ^ 32 by omega)] at ha
    have := a.isLt; simp only [In]; omega
  have hf' := hf.mono (R' := [(0x20000030, 0x20000054)]) (fun a ha => by simp only [In, or_false] at ha ⊢; omega)
  have hg := c5.trans hf'
  have hargs : Args _ 0x20000030 (name :: args) :=
    (c4.frame hf (by simp; omega) (by simp)).close (by rw [List.length_cons]; exact read_write_same _ _ _ _)
  refine Reach.seq (rt_main h (l := 0x267#32) (name := name) (args := args) (by decide) rfl c2 (by simp) (by simp [r13]) (by simp)
    hargs hn (by simp only [total] at ht; omega) ((hg.word (by decide)).trans b7) ((hg.read (by decide)).trans b8)
    ⟨(hg.word (by decide)).trans b9, fun i hi => absurd hi (Nat.not_lt_zero i)⟩) ?_
  rintro d ⟨⟨d1, d2, d3, d4⟩, d5, d6, d7⟩
  have q5 := d4 4 (by decide) (by decide)
  simp [r5] at d1 q5
  have herr := (d7.word (p := 0x2002100C#32) (by decide)).trans ((hg.word (by decide)).trans b10)
  hstep (i266 h) [d1, d5, q5]
  hstep (i268 h) []
  hstep (i26a h) [q5]
  have hfe : Frame [(0x20021000, 0x20021008)] d.mem
    (Mem.write (Mem.write d.mem .w 0x20021004#32 0#32) .w 0x20021000#32 1#32) := by frames
  refine .done ⟨?_, by simp [Size.trunc], by simp (disch := decide) [read_write_disj, Size.trunc], d6.frame hfe ?_ (by simp),
    (hfe.word (by decide)).trans herr⟩
  · rw [step_at (i26c h) (by rfl) (by exact d2)]
    simp [exec, Cond.holds]
  · have := echo_length args
    simp only [total] at ht; omega

/-- **echo on ARMv6-M.** Reset the board from any state `s₀` whose memory has the arguments in the input
part of the mailbox: at most 7 of them after the program's name, C strings that take at most 256 bytes with
their zeros. The rest of memory, registers and flags are arbitrary. Then the program runs without a
fault to a branch to itself, with `done` set, status 0, the bytes `echo args` on standard output and
nothing on standard error. -/
theorem echo_v6m (s₀ : State) (name : List Byte) (args : List (List Byte)) (hi : Input s₀.mem name args)
    (hn : args.length ≤ 7) (ht : total (name :: args) ≤ 256) :
    ∃ s, reset (cfg flash) s₀ = .next s ∧ ∃ n t, Path (cfg flash) Any n s t ∧ Final flash (echo args) t := by
  have w0 : (cfg flash).rom.read .w 0#32 = 0x20010000#32 := by pword h
  have w1 : (cfg flash).rom.read .w 4#32 = 0x00000211#32 := by pword h
  refine ⟨_, reset_next w0 w1 (by decide) s₀, run h (name := name) (args := args) ?_ ?_ ?_ hi hn ht⟩
  · rfl
  · rfl
  · simp

end
end EchoV6m
