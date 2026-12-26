import CortexM.Embedded.HostTactic
/-!
What `echo` works on, for both images: strings in memory, the output that the host collects, and the
mailbox. The layout is that of the runtime: the host puts the arguments at 0x20020000 before reset, the
program puts its output at 0x20021000.
-/
namespace Echo
open CortexM.Machine

/-- The bytes `bs` lie at address `p`. -/
def Bytes (m : Mem) (p : Nat) (bs : List Byte) : Prop :=
  ∀ i (h : i < bs.length), m (BitVec.ofNat 32 (p + i)) = bs[i]

/-- A C string: its bytes, none of them 0, and then 0. -/
structure Str (m : Mem) (p : Nat) (bs : List Byte) : Prop where
  bytes : Bytes m p bs
  zero : m (BitVec.ofNat 32 (p + bs.length)) = 0
  nonzero : 0 ∉ bs

/-- The output so far is `o`: its length at 0x20021008 and its bytes from 0x20021010. -/
structure Out (m : Mem) (o : List Byte) : Prop where
  len : m.read .w 0x20021008#32 = BitVec.ofNat 32 o.length
  bytes : Bytes m 0x20021010 o

/-- What writing output changes. -/
def outRange : List (Nat × Nat) := [(0x20021008, 0x2002100C), (0x20021010, 0x20022010)]

variable {m m' : Mem} {p q : Nat} {bs o : List Byte} {b : Byte} {R : List (Nat × Nat)}

theorem Bytes.frame (h : Bytes m p bs) (hf : Frame R m m') (hp : p + bs.length < 2 ^ 32)
    (hR : ∀ i < bs.length, ∀ r ∈ R, ¬ (r.1 ≤ p + i ∧ p + i < r.2)) : Bytes m' p bs := by
  intro i hi
  rw [hf _ (by rw [in_ad (by omega)]; rintro ⟨r, hr, hx⟩; exact hR i hi r hr hx)]
  exact h i hi

theorem Str.frame (h : Str m p bs) (hf : Frame R m m') (hp : p + bs.length < 2 ^ 32)
    (hR : ∀ i ≤ bs.length, ∀ r ∈ R, ¬ (r.1 ≤ p + i ∧ p + i < r.2)) : Str m' p bs := by
  refine ⟨h.bytes.frame hf hp fun i hi => hR i (by omega), ?_, h.nonzero⟩
  rw [hf _ (by rw [in_ad (by omega)]; rintro ⟨r, hr, hx⟩; exact hR _ (Nat.le_refl _) r hr hx)]
  exact h.zero

theorem byte_ne_zero {b : Byte} (h : b ≠ 0) : ¬ b.setWidth 32 = 0#32 := by
  intro e; apply h
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  have := b.isLt; simp; omega

/-- One more byte of output. -/
theorem Out.push (h : Out m o) (hl : o.length < 4096) :
    Out (Mem.write (Mem.write m .b (BitVec.ofNat 32 (0x20021010 + o.length)) (b.setWidth 32)) .w
      0x20021008#32 (BitVec.ofNat 32 (o.length + 1))) (o ++ [b]) := by
  refine ⟨by simp [Size.trunc], ?_⟩
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  rw [show (0x20021008#32 : Word) = BitVec.ofNat 32 0x20021008 from rfl,
    write_word_ad (by omega) (by omega) (by omega), write_byte_ad (by omega) (by omega)]
  by_cases e : i = o.length
  · subst e; simp
  · rw [ite_eq_right (by omega), h.bytes i (by omega), List.getElem_append_left]

theorem push_frame {v w : Word} {n : Nat} (hl : n < 4096) :
    Frame outRange m (Mem.write (Mem.write m .b (BitVec.ofNat 32 (0x20021010 + n)) v) .w 0x20021008#32 w) := by
  refine Frame.write (Frame.write .refl ?_) ?_
  · intro a ha
    have := toNat_ad (a := 0x20021010 + n) (by omega)
    simp only [Size.bytes, BitVec.toNat_sub, this] at ha
    have := a.isLt
    simp only [In, outRange]; omega
  · intro a ha
    simp only [Size.bytes, BitVec.toNat_sub, BitVec.toNat_ofNat] at ha
    have := a.isLt
    simp only [In, outRange]; omega

theorem read_len {v : Word} {n : Nat} (hl : n < 4096) :
    (Mem.write m .b (BitVec.ofNat 32 (0x20021010 + n)) v).read .w 0x20021008#32 = m.read .w 0x20021008#32 := by
  apply read_write_disj
  have := toNat_ad (a := 0x20021010 + n) (by omega)
  apply Disj.of_nat <;> simp only [Size.bytes, this, BitVec.toNat_ofNat] <;> omega

/-- Registers outside R4 to R11 do not count for the caller. -/
theorem keep_upd {f g : Reg → Word} {i : Reg} {v : Word} (hi : ¬ (4 ≤ i.val ∧ i.val ≤ 11))
    (h : ∀ j : Reg, 4 ≤ j.val → j.val ≤ 11 → f j = g j) :
    ∀ j : Reg, 4 ≤ j.val → j.val ≤ 11 → upd f i v j = g j := by
  intro j a b
  rw [upd_ne]; · exact h j a b
  rintro rfl; exact hi ⟨a, b⟩

macro "keeps" h:term : tactic => `(tactic| (
  try dsimp only
  repeat (refine keep_upd (by decide) ?_)
  exact $h))

theorem each {f g : Reg → Word} (h : ∀ j : Reg, 4 ≤ j.val → j.val ≤ 11 → f j = g j) :
    f 4 = g 4 ∧ f 5 = g 5 ∧ f 6 = g 6 ∧ f 7 = g 7 ∧ f 8 = g 8 ∧ f 9 = g 9 ∧ f 10 = g 10 ∧ f 11 = g 11 :=
  ⟨h 4 (by decide) (by decide), h 5 (by decide) (by decide), h 6 (by decide) (by decide),
    h 7 (by decide) (by decide), h 8 (by decide) (by decide), h 9 (by decide) (by decide),
    h 10 (by decide) (by decide), h 11 (by decide) (by decide)⟩

theorem byte_at {m : Mem} {a : Nat} {v : Word} (h : a < 2 ^ 32) :
    Mem.write m .b (BitVec.ofNat 32 a) v (BitVec.ofNat 32 a) = v.setWidth 8 := by
  rw [write_byte_ad h h, ite_eq_left rfl]

theorem Bytes.single {m : Mem} {a : Nat} {b : Byte} (h : a < 2 ^ 32) :
    Bytes (Mem.write m .b (BitVec.ofNat 32 a) (b.setWidth 32)) a [b] := by
  intro i hi
  have : i = 0 := by simpa using hi
  subst this
  exact (byte_at h).trans (by simp)

/-- What a function changes that has its frame and those of its callees between `lo` and its stack
pointer and that writes output. -/
def touched (lo sp : Nat) : List (Nat × Nat) := (lo, sp) :: outRange

theorem _root_.CortexM.Machine.Frame.grow {lo lo' sp sp' : Nat} (h : Frame (touched lo sp) m m')
    (h1 : lo' ≤ lo) (h2 : sp ≤ sp') : Frame (touched lo' sp') m m' :=
  h.mono fun _ => Or.imp (fun x => ⟨Nat.le_trans h1 x.1, Nat.lt_of_lt_of_le x.2 h2⟩) id

theorem _root_.CortexM.Machine.Frame.stack {lo sp : Nat} (h : Frame [(lo, sp)] m m') :
    Frame (touched lo sp) m m' := h.mono fun _ => Or.imp id False.elim

/-- What `putword` changes: output, stack, and the flag that says that a word was written before. -/
def wordRange (sp : Nat) : List (Nat × Nat) := (0x2000002C, 0x2000002D) :: touched 0x2000FF00 sp

theorem toWord {sp sp' : Nat} {m m' : Mem} (h : Frame (touched 0x2000FF00 sp) m m') (h2 : sp ≤ sp') :
    Frame (wordRange sp') m m' := (h.grow (Nat.le_refl _) h2).mono fun _ => .inr

/-- Proves that a chain of stores at known addresses stays in known ranges. -/
macro "frames" : tactic => `(tactic| (
  repeat (refine Frame.write ?_ (by
    intro a ha
    simp only [Size.bytes, BitVec.toNat_sub, BitVec.toNat_ofNat] at ha
    have := a.isLt
    simp only [In]
    omega))
  exact Frame.refl))

theorem Out.frame (h : Out m o) (hf : Frame R m m') (ho : o.length ≤ 4096)
    (hR : ∀ r ∈ R, r.2 ≤ 0x20021008 ∨ 0x20022010 ≤ r.1) : Out m' o := by
  refine ⟨?_, h.bytes.frame hf (by omega) fun i hi r hr hx => ?_⟩
  · rw [hf.read, h.len]
    intro i hi
    rw [show (0x20021008#32 : Word) = BitVec.ofNat 32 0x20021008 from rfl, ad_add,
      in_ad (by simp only [Size.bytes] at hi; omega)]
    rintro ⟨r, hr, hx⟩
    simp only [Size.bytes] at hi
    have := hR r hr; omega
  · have := hR r hr; omega

/-- The null-terminated array of pointers at `q`, to these strings in the host's input. -/
def Args (m : Mem) : Nat → List (List Byte) → Prop
  | q, [] => m.read .w (BitVec.ofNat 32 q) = 0#32
  | q, w :: ws => (∃ p, m.read .w (BitVec.ofNat 32 q) = BitVec.ofNat 32 p ∧ 0x20020008 ≤ p ∧
      p + w.length < 0x20021000 ∧ Str m p w) ∧ Args m (q + 4) ws

/-- Ranges that miss the pointer array and the host's input. -/
def Clear (R : List (Nat × Nat)) : Prop :=
  ∀ r ∈ R, (r.2 ≤ 0x20000030 ∨ 0x20000054 ≤ r.1) ∧ (r.2 ≤ 0x20020000 ∨ 0x20021000 ≤ r.1)

theorem read_word_ad (hf : Frame R m m') {q : Nat} (hq : q + 4 ≤ 2 ^ 32)
    (hR : ∀ r ∈ R, r.2 ≤ q ∨ q + 4 ≤ r.1) :
    m'.read .w (BitVec.ofNat 32 q) = m.read .w (BitVec.ofNat 32 q) := by
  apply hf.read
  intro i hi
  simp only [Size.bytes] at hi
  rw [ad_add, in_ad (by omega)]
  rintro ⟨r, hr, hx⟩
  have := hR r hr; omega

theorem Args.frame {ws : List (List Byte)} (hf : Frame R m m') (hR : Clear R) : ∀ {q : Nat}, Args m q ws → 0x20000030 ≤ q →
    q + 4 * ws.length + 4 ≤ 0x20000054 → Args m' q ws := by
  induction ws with
  | nil =>
    intro q h h1 h2
    simp only [List.length_nil] at h2
    simp only [Args] at h ⊢
    rw [read_word_ad hf (by omega) fun r hr => by have := (hR r hr).1; omega]; exact h
  | cons w ws ih =>
    intro q h h1 h2
    simp only [List.length_cons] at h2
    obtain ⟨⟨p, h3, h4, h5, h6⟩, h7⟩ := h
    refine ⟨⟨p, ?_, h4, h5, h6.frame hf (by omega) fun i hi r hr => by have := (hR r hr).2; omega⟩,
      ih h7 (by omega) (by omega)⟩
    rw [read_word_ad hf (by omega) fun r hr => by have := (hR r hr).1; omega]; exact h3

/-- Room for the words and one byte after each. -/
def total : List (List Byte) → Nat
  | [] => 0
  | w :: ws => w.length + 1 + total ws

/-- As `Args`, without the null pointer at the end. -/
def Ptrs (m : Mem) : Nat → List (List Byte) → Prop
  | _, [] => True
  | q, w :: ws => (∃ p, m.read .w (BitVec.ofNat 32 q) = BitVec.ofNat 32 p ∧ 0x20020008 ≤ p ∧
      p + w.length < 0x20021000 ∧ Str m p w) ∧ Ptrs m (q + 4) ws

theorem Ptrs.close {ws : List (List Byte)} : ∀ {q : Nat}, Ptrs m q ws →
    m.read .w (BitVec.ofNat 32 (q + 4 * ws.length)) = 0#32 → Args m q ws := by
  induction ws with
  | nil => intro q _ h; simpa [Args] using h
  | cons w ws ih =>
    intro q h h0
    exact ⟨h.1, ih h.2 (by rw [← h0, List.length_cons]; congr 2; omega)⟩

/-- A change outside the array and the host's input. -/
theorem Ptrs.frame {ws : List (List Byte)} (hf : Frame R m m') : ∀ {q : Nat}, Ptrs m q ws →
    q + 4 * ws.length ≤ 2 ^ 32 → (∀ r ∈ R, (r.2 ≤ q ∨ q + 4 * ws.length ≤ r.1) ∧ (r.2 ≤ 0x20020000 ∨ 0x20021000 ≤ r.1)) →
    Ptrs m' q ws := by
  induction ws with
  | nil => intros; trivial
  | cons w ws ih =>
    intro q h h2 hR
    simp only [List.length_cons] at h2 hR
    obtain ⟨⟨p, h3, h4, h5, h6⟩, h7⟩ := h
    refine ⟨⟨p, ?_, h4, h5, h6.frame hf (by omega) fun i hi r hr => by have := (hR r hr).2; omega⟩,
      ih h7 (by omega) fun r hr => by have := hR r hr; omega⟩
    rw [read_word_ad hf (by omega) fun r hr => by have := (hR r hr).1; omega]; exact h3

/-- C strings one after the other from `p` on. -/
def Layout (m : Mem) : Nat → List (List Byte) → Prop
  | _, [] => True
  | p, w :: ws => Str m p w ∧ Layout m (p + w.length + 1) ws

theorem Layout.frame {ws : List (List Byte)} (hf : Frame R m m') : ∀ {p : Nat}, Layout m p ws → 0x20020000 ≤ p →
    p + total ws ≤ 0x20021000 → (∀ r ∈ R, r.2 ≤ 0x20020000 ∨ 0x20021000 ≤ r.1) → Layout m' p ws := by
  induction ws with
  | nil => intros; trivial
  | cons w ws ih =>
    intro p h h1 h2 hR
    simp only [total] at h2
    exact ⟨h.1.frame hf (by omega) fun i hi r hr => by have := hR r hr; omega,
      ih h.2 (by omega) (by omega) hR⟩

/-- What the host puts into the mailbox before reset: the number of strings, and the strings, the
name of the program first. -/
structure Input (m : Mem) (name : List Byte) (args : List (List Byte)) : Prop where
  count : m.read .w 0x20020000#32 = BitVec.ofNat 32 (args.length + 1)
  strings : Layout m 0x20020008 (name :: args)

/-- Every word after a space. -/
def tails : List (List Byte) → List Byte
  | [] => []
  | w :: ws => 32 :: w ++ tails ws

/-- The words with single spaces between them. -/
def join : List (List Byte) → List Byte
  | [] => []
  | w :: ws => w ++ tails ws

/-- What `echo` prints for these arguments: they are joined by spaces, and a newline follows unless
the first one is `-n`, which is not printed. -/
def echo : List (List Byte) → List Byte
  | [] => [10#8]
  | a :: as => if a = [45#8, 110#8] then join as else join (a :: as) ++ [10#8]

theorem tails_length (ws : List (List Byte)) : (tails ws).length = total ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [tails, total, List.length_append, List.length_cons, ih]

theorem echo_length (args : List (List Byte)) : (echo args).length ≤ total args + 1 := by
  match args with
  | [] => simp [echo, total]
  | a :: as =>
    simp only [echo, total]
    split
    · match as with
      | [] => simp [join]
      | b :: bs => simp only [join, total, List.length_append, tails_length]; omega
    · simp only [join, List.length_append, tails_length, List.length_singleton]; omega

theorem clz_zero : (0#32).clz >>> 5 = 1#32 := by decide

theorem clz_ne_zero {x : Word} (h : ¬ x = 0#32) : x.clz >>> 5 = 0#32 := by
  have h1 : x.clz < 32#32 := BitVec.clz_lt_iff_ne_zero.mpr h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [BitVec.lt_def] at h1
  simp only [BitVec.toNat_ofNat] at h1 ⊢; omega

/-- A length below 4096, as the code tests it. -/
theorem len_shift {n : Nat} (h : n < 4096) : BitVec.ofNat 32 n >>> 12 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_ad (by omega), Nat.shiftRight_eq_div_pow]
  simp; omega

theorem ad_ne_zero {n : Nat} (h : 0 < n) (h' : n < 2 ^ 32) : ¬ BitVec.ofNat 32 n = 0#32 := by
  intro e; have := (ad_inj h' (by decide)).mp e; omega

theorem ad_sub_one (n : Nat) : BitVec.ofNat 32 (n + 1) - 1#32 = BitVec.ofNat 32 n := by
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

end Echo
