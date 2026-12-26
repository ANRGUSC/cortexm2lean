import CortexM.Embedded.Stm32
/-!
A plain board without peripherals (flash at 0, RAM at 0x20000000, as qemu's mps2-an385) and tools for
programs with functions, loops over strings and symbolic addresses.

* `Reach cfg s Q`: some instructions lead from `s` to a state with `Q`. Total correctness without a
  time bound.
* `Frame R m m'`: `m'` differs from `m` only inside the address ranges `R`.
* `Returned l s t`: what a function that was entered in `s` with return address `l` leaves by the
  procedure call standard.
* `hstep i h [facts]`: symbolic execution of the instruction that the listing theorem `i` names.
Addresses in memory facts are `BitVec.ofNat 32 a` with a natural number `a`.
-/
namespace CortexM.Machine

def plainRegions : List Region := [⟨0, 0x400000, .rom⟩, ⟨0x20000000, 0x400000, .ram true⟩]

def plainBoard (p : Profile) (flash : Mem) : Config := { profile := p, regions := plainRegions, rom := flash }

variable {p : Profile} {flash : Mem} {cfg : Config} {s t : State} {st : Bool} {sz : Size} {a v : Word}
  {P Q R : State → Prop} {m m' m'' : Mem}

/-! ### Reaching a state -/

def Reach (cfg : Config) (s : State) (Q : State → Prop) : Prop := ∃ n t, Path cfg Any n s t ∧ Q t

theorem Reach.done (h : Q s) : Reach cfg s Q := ⟨0, s, rfl, h⟩

theorem Reach.next (h : (step cfg s).andThen fun t => Reach cfg t Q) : Reach cfg s Q := by
  obtain ⟨t, hs, n, u, h1, h2⟩ := Result.of_andThen h
  exact ⟨n + 1, u, ⟨trivial, t, hs, h1⟩, h2⟩

theorem Reach.seq (h : Reach cfg s Q) (h' : ∀ t, Q t → Reach cfg t R) : Reach cfg s R := by
  obtain ⟨n, t, h1, h2⟩ := h
  obtain ⟨m, u, h3, h4⟩ := h' t h2
  exact ⟨n + m, u, h1.trans h3, h4⟩

/-! ### Changed memory -/

/-- Address in one of the ranges, each from its first number up to but not including the second. -/
def In : List (Nat × Nat) → Word → Prop
  | [], _ => False
  | r :: R, a => (r.1 ≤ a.toNat ∧ a.toNat < r.2) ∨ In R a

instance decIn : ∀ R a, Decidable (In R a)
  | [], _ => isFalse id
  | _ :: R, a => have := decIn R a; inferInstanceAs (Decidable (_ ∨ _))

def Frame (R : List (Nat × Nat)) (m m' : Mem) : Prop := ∀ a, ¬ In R a → m' a = m a

theorem Frame.refl {R} : Frame R m m := fun _ _ => rfl

theorem Frame.trans {R} (h : Frame R m m') (h' : Frame R m' m'') : Frame R m m'' :=
  fun a ha => (h' a ha).trans (h a ha)

theorem Frame.mono {R R'} (h : Frame R m m') (hR : ∀ a, In R a → In R' a) : Frame R' m m' :=
  fun a ha => h a fun hi => ha (hR a hi)

theorem Frame.write {R} (h : Frame R m m') {sz : Size} {p v : Word}
    (hp : ∀ a : Word, (a - p).toNat < sz.bytes → In R a) : Frame R m (Mem.write m' sz p v) := by
  intro a ha
  rw [write_frame _ _ _ _ _ (Nat.le_of_not_lt fun hl => ha (hp a hl))]
  exact h a ha

theorem Frame.read {R} (h : Frame R m m') {sz : Size} {p : Word}
    (hp : ∀ i < sz.bytes, ¬ In R (p + BitVec.ofNat 32 i)) : m'.read sz p = m.read sz p :=
  read_congr fun i hi => h _ (hp i hi)

/-- Reading back through a frame at a known address. -/
theorem Frame.word {R} (h : Frame R m m') {p : Word}
    (hp : (decide (¬ In R p) && decide (¬ In R (p + 1)) && decide (¬ In R (p + 2)) &&
      decide (¬ In R (p + 3))) = true) : m'.read .w p = m.read .w p := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  simp only [Mem.read, h _ hp.1.1.1, h _ hp.1.1.2, h _ hp.1.2, h _ hp.2]

/-! ### Addresses as numbers -/

theorem toNat_ad {a : Nat} (h : a < 2 ^ 32) : (BitVec.ofNat 32 a).toNat = a := by
  rw [BitVec.toNat_ofNat]; omega

theorem ad_add (a b : Nat) : BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem ad_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rwa [toNat_ad ha, toNat_ad hb] at this
  · rintro rfl; rfl

theorem in_ad {R} {a : Nat} (h : a < 2 ^ 32) : In R (BitVec.ofNat 32 a) ↔ ∃ r ∈ R, r.1 ≤ a ∧ a < r.2 := by
  induction R with
  | nil => simp [In]
  | cons r R ih => simp [In, ih, toNat_ad h]

theorem write_byte_ad {a x : Nat} (ha : a < 2 ^ 32) (hx : x < 2 ^ 32) :
    Mem.write m .b (BitVec.ofNat 32 a) v (BitVec.ofNat 32 x) =
      if x = a then v.setWidth 8 else m (BitVec.ofNat 32 x) := by
  by_cases h : x = a
  · subst h
    rw [ite_eq_left rfl, write_byte _ _ _ _ _ (by simp)]
    simp [BitVec.setWidth_eq_extractLsb']
  · rw [ite_eq_right h, write_frame]
    rw [BitVec.toNat_sub, toNat_ad ha, toNat_ad hx]; simp only [Size.bytes]; omega

theorem write_word_ad {a x : Nat} (ha : a + 4 < 2 ^ 32) (hx : x < 2 ^ 32) (h : x < a ∨ a + 4 ≤ x) :
    Mem.write m .w (BitVec.ofNat 32 a) v (BitVec.ofNat 32 x) = m (BitVec.ofNat 32 x) := by
  apply write_frame
  rw [BitVec.toNat_sub, toNat_ad (by omega), toNat_ad hx]; simp only [Size.bytes]; omega

/-! ### Loads and stores on the board -/

theorem plain_load_ram (hk : kindIn plainRegions a sz.bytes = some (.ram true))
    (ha : a.toNat % sz.bytes = 0) : s.load (plainBoard p flash) st sz a = .ok (s.mem.read sz a, s) :=
  load_ram hk fun _ => ha

theorem plain_load_rom (hk : kindIn plainRegions a sz.bytes = some .rom)
    (ha : a.toNat % sz.bytes = 0) : s.load (plainBoard p flash) st sz a = .ok (flash.read sz a, s) :=
  load_rom hk fun _ => ha

theorem plain_store_ram (hk : kindIn plainRegions a sz.bytes = some (.ram true))
    (ha : a.toNat % sz.bytes = 0) : s.store (plainBoard p flash) st sz a v =
      .ok { s with mem := Mem.write s.mem sz a v } := store_ram hk fun _ => ha

theorem ram_ad {a n : Nat} (h1 : 0x20000000 ≤ a) (h2 : a + n ≤ 0x20400000) :
    kindIn plainRegions (BitVec.ofNat 32 a) n = some (.ram true) := by
  have e := toNat_ad (a := a) (by omega)
  simp only [kindIn, plainRegions, Region.covers, e]
  show (if decide (0 ≤ a ∧ a + n ≤ 0 + 0x400000) then some Kind.rom else
    if decide (0x20000000 ≤ a ∧ a + n ≤ 0x20000000 + 0x400000) then some (Kind.ram true) else none) = _
  rw [ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]

/-- Byte and word access at `ofNat a` in RAM. -/
theorem ldb {a : Nat} (h1 : 0x20000000 ≤ a) (h2 : a < 0x20400000) (s : State) (st : Bool) :
    s.load (plainBoard p flash) st .b (BitVec.ofNat 32 a) =
      .ok ((s.mem (BitVec.ofNat 32 a)).setWidth 32, s) :=
  plain_load_ram (ram_ad h1 h2) (Nat.mod_one _)

theorem stb {a : Nat} (h1 : 0x20000000 ≤ a) (h2 : a < 0x20400000) (s : State) (st : Bool) (v : Word) :
    s.store (plainBoard p flash) st .b (BitVec.ofNat 32 a) v =
      .ok { s with mem := Mem.write s.mem .b (BitVec.ofNat 32 a) v } :=
  plain_store_ram (ram_ad h1 h2) (Nat.mod_one _)

theorem ldw {a : Nat} (h1 : 0x20000000 ≤ a) (h2 : a + 4 ≤ 0x20400000) (h3 : a % 4 = 0) (s : State) (st : Bool) :
    s.load (plainBoard p flash) st .w (BitVec.ofNat 32 a) = .ok (s.mem.read .w (BitVec.ofNat 32 a), s) :=
  plain_load_ram (ram_ad h1 h2) (by rw [toNat_ad (by omega)]; exact h3)

theorem stw {a : Nat} (h1 : 0x20000000 ≤ a) (h2 : a + 4 ≤ 0x20400000) (h3 : a % 4 = 0) (s : State) (st : Bool)
    (v : Word) : s.store (plainBoard p flash) st .w (BitVec.ofNat 32 a) v =
      .ok { s with mem := Mem.write s.mem .w (BitVec.ofNat 32 a) v } :=
  plain_store_ram (ram_ad h1 h2) (by rw [toNat_ad (by omega)]; exact h3)

/-! ### Function calls -/

/-- A return address into the image. -/
def Link (l : Word) : Prop := l.getLsbD 0 = true ∧ l < 0xF0000000#32

instance (l) : Decidable (Link l) := inferInstanceAs (Decidable (_ ∧ _))

theorem Link.bx {l : Word} (h : Link l) (s : State) :
    bxTo cfg l s = .next { s with pc := l &&& 0xFFFFFFFE#32 } := by
  have : ¬ (s.sys.ipsr ≠ 0 ∧ 0xF0000000#32 ≤ l) := fun h' => BitVec.not_le.mpr h.2 h'.2
  rw [bxTo, ite_eq_right this, ite_eq_left h.1]

/-- Back at the caller: stack pointer and R4 to R11 as at entry. -/
structure Returned (l : Word) (s t : State) : Prop where
  pc : t.pc = l &&& 0xFFFFFFFE#32
  it : t.it = 0
  sp : t.r 13 = s.r 13
  keep : ∀ j : Reg, 4 ≤ j.val → j.val ≤ 11 → t.r j = s.r j

theorem Returned.trans {l : Word} {s t u : State} (h : t.r 13 = s.r 13)
    (hk : ∀ j : Reg, 4 ≤ j.val → j.val ≤ 11 → t.r j = s.r j) (h' : Returned l t u) : Returned l s u :=
  ⟨h'.pc, h'.it, h'.sp.trans h, fun j a b => (h'.keep j a b).trans (hk j a b)⟩

/-- Proves `∀ j, 4 ≤ j → j ≤ 11 → ...` register by register. -/
theorem keep_of {f g : Reg → Word} (h4 : f 4 = g 4) (h5 : f 5 = g 5) (h6 : f 6 = g 6) (h7 : f 7 = g 7)
    (h8 : f 8 = g 8) (h9 : f 9 = g 9) (h10 : f 10 = g 10) (h11 : f 11 = g 11) :
    ∀ j : Reg, 4 ≤ j.val → j.val ≤ 11 → f j = g j := by
  intro j a b
  have : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by
    rcases j with ⟨j, hj⟩; simp only [Fin.ext_iff] at *; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ### Reading the image -/

theorem Holds.plain_instr {img : Image} (h : Holds flash img) {a : Word} {x}
    (hx : (img.has a 4 && decide (a.toNat < 0xFFFFFFF0) &&
      instrAt (plainBoard p img.rom) a == some x) = true) : instrAt (plainBoard p flash) a = some x := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  obtain ⟨⟨h1, h2⟩, h4⟩ := hx
  rw [← h4]
  exact instrAt_congr rfl rfl fun i hi => h.byte h1 hi (by omega)

theorem Holds.plain_read {img : Image} (h : Holds flash img) {a v : Word} {sz : Size}
    (hx : (img.has a 4 && decide (a.toNat < 0xFFFFFFF0) && img.rom.read sz a == v) = true) :
    flash.read sz a = v := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  obtain ⟨⟨h1, h2⟩, h4⟩ := hx
  rw [← h4]
  exact read_congr fun i hi => h.byte h1 (by have : sz.bytes ≤ 4 := by cases sz <;> decide
                                             omega) (by omega)

end CortexM.Machine
