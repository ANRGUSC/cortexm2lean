import CortexM.Prove.Truth
/-!
Tables of the image at an index of many bits.

A read through the image walks its list of blocks, which costs the kernel thousands of steps. Here the bytes of one
table are one number (`Packed`), a read is a shift and a mask (`rdP`, `rdT`), and a truth table over many input bits is
compared with the table block by block (`TV.blk`): inside a block of `2 ^ o` assignments the index runs through
consecutive entries, so the block is a slice of the packed bit planes of the table.
-/
namespace CortexM.Prove
open CortexM.Machine

/-! ### The bytes of a table as one number -/

theorem testBit_add_mul {b a i : Nat} (hb : b < 2 ^ i) (j : Nat) :
    (b + 2 ^ i * a).testBit j = if j < i then b.testBit j else a.testBit (j - i) := by
  rw [Nat.add_comm]; exact Nat.testBit_two_pow_mul_add a hb j

theorem and_dec_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (x : Bool) : (decide p && x) = (decide q && x) := by
  by_cases hp : p
  · rw [decide_eq_true hp, decide_eq_true (h.1 hp)]
  · rw [decide_eq_false hp, decide_eq_false (fun hq => hp (h.2 hq))]

/-- Numbers of `B` bits as one number, the first lowest. -/
def packB (B : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => b % 2 ^ B + 2 ^ B * packB B bs

theorem packB_bit {B : Nat} (hB : 0 < B) : ∀ (bs : List Nat) (j : Nat),
    (packB B bs).testBit j = (bs.getD (j / B) 0).testBit (j % B)
  | [], j => by simp [packB]
  | b :: bs, j => by
    rw [packB, testBit_add_mul (Nat.mod_lt _ (Nat.two_pow_pos _))]
    by_cases h : j < B
    · rw [ite_eq_left h, Nat.testBit_mod_two_pow, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, decide_eq_true h]
      simp
    · have e : j = (j - B) + B := by omega
      rw [ite_eq_right h, packB_bit hB bs (j - B)]
      conv => rhs; rw [e, Nat.add_div_right _ hB, Nat.add_mod_right]
      simp

/-- The blocks of a chunk as one number: byte `i` is at bits `8 * i`. -/
def packBlocks (bs : List Nat) : Nat := packB 8192 bs
theorem packBlocks_bit (bs : List Nat) (j : Nat) : (packBlocks bs).testBit j = (bs.getD (j / 8192) 0).testBit (j % 8192) :=
  packB_bit (by omega) bs j

theorem tshr (x i j : Nat) : (Nat.shiftRight x i).testBit j = x.testBit (i + j) := Nat.testBit_shiftRight x

/-- `n` bytes at byte `i` of a packed number. -/
def rdP (T i n : Nat) : Nat := Nat.land (Nat.shiftRight T (8 * i)) (2 ^ (8 * n) - 1)

theorem rdP_bit (T i n j : Nat) : (rdP T i n).testBit j = (decide (j < 8 * n) && T.testBit (8 * i + j)) := by
  show (Nat.land (Nat.shiftRight T (8 * i)) (2 ^ (8 * n) - 1)).testBit j = _
  rw [tland, tshr, Nat.testBit_two_pow_sub_one, Bool.and_comm]

theorem rdP_lt (T i n : Nat) : rdP T i n < 2 ^ (8 * n) := by
  show (T >>> (8 * i)) &&& (2 ^ (8 * n) - 1) < _
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rdP_succ (T i n : Nat) : rdP T i (n + 1) = rdP T i 1 + 2 ^ 8 * rdP T (i + 1) n := by
  have hb : rdP T i 1 < 2 ^ 8 := rdP_lt T i 1
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_add_mul hb, rdP_bit, rdP_bit, rdP_bit]
  by_cases h : j < 8
  · rw [ite_eq_left h]; exact and_dec_congr ⟨fun _ => by omega, fun _ => by omega⟩ _
  · rw [ite_eq_right h, show 8 * (i + 1) + (j - 8) = 8 * i + j by omega]
    exact and_dec_congr ⟨fun _ => by omega, fun _ => by omega⟩ _

theorem rdP2 (T i : Nat) : rdP T i 2 = rdP T i 1 + 2 ^ 8 * rdP T (i + 1) 1 := rdP_succ T i 1
theorem rdP4 (T i : Nat) : rdP T i 4 = rdP T i 1 + 2 ^ 8 * (rdP T (i + 1) 1 + 2 ^ 8 * (rdP T (i + 2) 1 + 2 ^ 8 * rdP T (i + 3) 1)) := by
  have h1 : rdP T i 4 = rdP T i 1 + 2 ^ 8 * rdP T (i + 1) 3 := rdP_succ T i 3
  have h2 : rdP T (i + 1) 3 = rdP T (i + 1) 1 + 2 ^ 8 * rdP T (i + 2) 2 := rdP_succ T (i + 1) 2
  have h3 : rdP T (i + 2) 2 = rdP T (i + 2) 1 + 2 ^ 8 * rdP T (i + 3) 1 := rdP_succ T (i + 2) 1
  rw [h1, h2, h3]

/-- The bytes `[k, k + len)` of the image are the number `T`. -/
structure Packed (img : Image) (k : Word) (len T : Nat) : Prop where
  bytes : ∀ i, i < len → (img.rom (BitVec.ofNat 32 i + k)).toNat = rdP T i 1

theorem addr_add (i c : Nat) (k : Word) : BitVec.ofNat 32 i + k + BitVec.ofNat 32 c = BitVec.ofNat 32 (i + c) + k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem read_packed {img : Image} {k : Word} {len T : Nat} (h : Packed img k len T) (sz : Size) (i : Nat)
    (hi : i + sz.bytes ≤ len) : (img.rom.read sz (BitVec.ofNat 32 i + k)).toNat = rdP T i sz.bytes := by
  have hb (c : Nat) (hc : i + c < len) :
      (img.rom (BitVec.ofNat 32 i + k + BitVec.ofNat 32 c)).toNat = rdP T (i + c) 1 := by
    rw [addr_add]; exact h.bytes _ hc
  have hlt (j : Nat) : rdP T j 1 < 2 ^ 8 := rdP_lt T j 1
  cases sz
  · have h0 := h.bytes i (by simp only [Size.bytes] at hi; omega)
    show ((img.rom (BitVec.ofNat 32 i + k)).setWidth 32).toNat = rdP T i 1
    rw [BitVec.toNat_setWidth, h0]; have := hlt i; omega
  · have h0 := h.bytes i (by simp only [Size.bytes] at hi; omega)
    have h1 := hb 1 (by simp only [Size.bytes] at hi; omega)
    show ((img.rom (BitVec.ofNat 32 i + k + BitVec.ofNat 32 1) ++ img.rom (BitVec.ofNat 32 i + k)).setWidth 32).toNat = rdP T i 2
    rw [BitVec.toNat_setWidth, tn_app, h0, h1, rdP2]
    have := hlt i; have := hlt (i + 1); omega
  · have h0 := h.bytes i (by simp only [Size.bytes] at hi; omega)
    have h1 := hb 1 (by simp only [Size.bytes] at hi; omega)
    have h2 := hb 2 (by simp only [Size.bytes] at hi; omega)
    have h3 := hb 3 (by simp only [Size.bytes] at hi; omega)
    show (img.rom (BitVec.ofNat 32 i + k + BitVec.ofNat 32 3) ++ img.rom (BitVec.ofNat 32 i + k + BitVec.ofNat 32 2) ++
      img.rom (BitVec.ofNat 32 i + k + BitVec.ofNat 32 1) ++ img.rom (BitVec.ofNat 32 i + k)).toNat = rdP T i 4
    rw [tn_app, tn_app, tn_app, h0, h1, h2, h3, rdP4]
    have := hlt i; have := hlt (i + 1); have := hlt (i + 2); have := hlt (i + 3); omega

/-- The chunk that holds all of `[lo, hi)`, when no chunk before it touches that range. -/
def chunkOf : List Chunk → Nat → Nat → Option Chunk
  | [], _, _ => none
  | c :: cs, lo, hi =>
    bif Nat.ble c.base.toNat lo && Nat.ble hi (c.base.toNat + c.size) then some c
    else bif Nat.ble (c.base.toNat + c.size) lo || Nat.ble hi c.base.toNat then chunkOf cs lo hi else none

theorem chunkOf_in {cs : List Chunk} {lo hi : Nat} {c : Chunk} (h : chunkOf cs lo hi = some c) :
    c.base.toNat ≤ lo ∧ hi ≤ c.base.toNat + c.size := by
  induction cs with
  | nil => simp [chunkOf] at h
  | cons c' cs ih =>
    cases e1 : (Nat.ble c'.base.toNat lo && Nat.ble hi (c'.base.toNat + c'.size)) with
    | true =>
      simp only [chunkOf, e1, Bool.cond_true, Option.some.injEq] at h
      subst h
      simpa only [Bool.and_eq_true, Nat.ble_eq] using e1
    | false =>
      cases e2 : (Nat.ble (c'.base.toNat + c'.size) lo || Nat.ble hi c'.base.toNat) with
      | false => simp [chunkOf, e1, e2] at h
      | true => simp only [chunkOf, e1, e2, Bool.cond_true, Bool.cond_false] at h; exact ih h

theorem chunkOf_mem {cs : List Chunk} {lo hi : Nat} {c : Chunk} (h : chunkOf cs lo hi = some c)
    (other : Mem) (a : Word) (h1 : lo ≤ a.toNat) (h2 : a.toNat < hi) :
    chunkMem cs other a = c.byte (a.toNat - c.base.toNat) := by
  induction cs with
  | nil => simp [chunkOf] at h
  | cons c' cs ih =>
    cases e1 : (Nat.ble c'.base.toNat lo && Nat.ble hi (c'.base.toNat + c'.size)) with
    | true =>
      simp only [chunkOf, e1, Bool.cond_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, Nat.ble_eq] at e1
      have hc : c'.base.toNat ≤ a.toNat ∧ a.toNat - c'.base.toNat < c'.size := by omega
      show (if c'.base.toNat ≤ a.toNat ∧ a.toNat - c'.base.toNat < c'.size then c'.byte (a.toNat - c'.base.toNat)
        else chunkMem cs other a) = _
      rw [ite_eq_left hc]
    | false =>
      cases e2 : (Nat.ble (c'.base.toNat + c'.size) lo || Nat.ble hi c'.base.toNat) with
      | false => simp [chunkOf, e1, e2] at h
      | true =>
        simp only [chunkOf, e1, e2, Bool.cond_true, Bool.cond_false] at h
        simp only [Bool.or_eq_true, Nat.ble_eq] at e2
        have hc : ¬ (c'.base.toNat ≤ a.toNat ∧ a.toNat - c'.base.toNat < c'.size) := by omega
        show (if c'.base.toNat ≤ a.toNat ∧ a.toNat - c'.base.toNat < c'.size then c'.byte (a.toNat - c'.base.toNat)
          else chunkMem cs other a) = _
        rw [ite_eq_right hc]; exact ih h

/-- The bytes `[lo, lo + len)` of the chunks as one number, 0 if they are not in one chunk. -/
def packAt (cs : List Chunk) (lo len : Nat) : Nat :=
  match chunkOf cs lo (lo + len) with
  | some c => Nat.land (Nat.shiftRight (packBlocks c.blocks) (8 * (lo - c.base.toNat))) (2 ^ (8 * len) - 1)
  | none => 0
/-- `[lo, lo + len)` lies in one chunk and its bytes are the number `T`. -/
def packOk (cs : List Chunk) (lo len T : Nat) : Bool :=
  match chunkOf cs lo (lo + len) with
  | some c => Nat.beq (Nat.land (Nat.shiftRight (packBlocks c.blocks) (8 * (lo - c.base.toNat))) (2 ^ (8 * len) - 1)) T
  | none => false
/-- The number of bytes from `lo` to the end of its chunk, at most `max`; 0 outside the chunks. -/
def roomAt (cs : List Chunk) (lo max : Nat) : Nat :=
  match chunkOf cs lo (lo + 1) with
  | some c => Nat.min max (c.base.toNat + c.size - lo)
  | none => 0

theorem packed_of {img : Image} {k : Word} {len T : Nat} (hw : Nat.ble (k.toNat + len) (2 ^ 32) = true)
    (h : packOk img.code k.toNat len T = true) : Packed img k len T := by
  constructor; intro i hi
  have hw := Nat.le_of_ble_eq_true hw
  unfold packOk at h
  cases e : chunkOf img.code k.toNat (k.toNat + len) with
  | none => rw [e] at h; simp at h
  | some c =>
    rw [e] at h
    have hT := Nat.eq_of_beq_eq_true h
    have ha : (BitVec.ofNat 32 i + k).toNat = k.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hm := chunkOf_mem e (fun _ => 0) (BitVec.ofNat 32 i + k) (by omega) (by omega)
    obtain ⟨hlo, _⟩ := chunkOf_in e
    show (chunkMem img.code (fun _ => 0) (BitVec.ofNat 32 i + k)).toNat = _
    rw [hm, ha, ← hT]
    apply Nat.eq_of_testBit_eq; intro b
    show ((BitVec.ofNat 8 (c.blocks.getD ((k.toNat + i - c.base.toNat) / blockBytes) 0 >>>
      (8 * ((k.toNat + i - c.base.toNat) % blockBytes)))).toNat).testBit b = _
    simp only [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, rdP_bit, tland, tshr,
      Nat.testBit_two_pow_sub_one, packBlocks_bit]
    by_cases hb : b < 8
    · have e1 : (8 * (k.toNat - c.base.toNat) + (8 * i + b)) / 8192 = (k.toNat + i - c.base.toNat) / blockBytes := by
        show _ / 8192 = _ / 1024; omega
      have e2 : (8 * (k.toNat - c.base.toNat) + (8 * i + b)) % 8192 = 8 * ((k.toNat + i - c.base.toNat) % blockBytes) + b := by
        show _ % 8192 = 8 * (_ % 1024) + b; omega
      have e3 : 8 * i + b < 8 * len := by omega
      rw [e1, e2, decide_eq_true hb, decide_eq_true e3]
      simp
    · rw [decide_eq_false hb]; simp

/-- A read at index `i` from `k`: from the packed bytes when they hold it, through the image otherwise. Equal to the
read through the image for every index, so a term can be rewritten without side conditions. -/
def rdT (img : Image) (k : Word) (len T : Nat) (sz : Size) (i : Nat) : Nat :=
  bif Nat.ble (i + sz.bytes) len then rdP T i sz.bytes else (img.rom.read sz (BitVec.ofNat 32 i + k)).toNat

theorem rdT_eq {img : Image} {k : Word} {len T : Nat} (h : Packed img k len T) (sz : Size) (i : Nat) :
    (img.rom.read sz (BitVec.ofNat 32 i + k)).toNat = rdT img k len T sz i := by
  unfold rdT
  cases e : Nat.ble (i + sz.bytes) len with
  | true => rw [Bool.cond_true]; exact read_packed h sz i (Nat.le_of_ble_eq_true e)
  | false => rw [Bool.cond_false]

theorem read_lt (m : Mem) (sz : Size) (a : Word) : (m.read sz a).toNat < 2 ^ (8 * sz.bytes) := by
  cases sz
  · show ((m a).setWidth 32).toNat < 2 ^ 8
    rw [BitVec.toNat_setWidth]; have := (m a).isLt; omega
  · show ((m (a + 1) ++ m a).setWidth 32).toNat < 2 ^ 16
    rw [BitVec.toNat_setWidth]; have := (m (a + 1) ++ m a).isLt; omega
  · exact (m.read .w a).isLt

/-- All entries of `bytes` bytes below entry `n` of a packed table are at most `B`. -/
theorem packed_le {img : Image} {k : Word} {len T : Nat} (h : Packed img k len T) (sz : Size) {i : Word} {n B : Nat}
    (hn : Nat.ble (n * sz.bytes) len = true) (hi : i.toNat < n * sz.bytes) (hs : i.toNat % sz.bytes = 0)
    (hB : ∀ e, e < n → Nat.ble (rdP T (e * sz.bytes) sz.bytes) B = true) :
    (img.rom.read sz (i + k)).toNat ≤ B := by
  have hn := Nat.le_of_ble_eq_true hn
  have e : BitVec.ofNat 32 i.toNat = i := by simp
  have hd := Nat.div_add_mod i.toNat sz.bytes
  rw [hs, Nat.add_zero, Nat.mul_comm] at hd
  have he : i.toNat / sz.bytes < n := Nat.lt_of_not_le (fun hle => by
    have := Nat.mul_le_mul_right sz.bytes hle
    rw [hd] at this; omega)
  have h1 := Nat.le_of_ble_eq_true (hB _ he)
  rw [hd] at h1
  have h2 := read_packed h sz i.toNat (by
    have : (i.toNat / sz.bytes + 1) * sz.bytes ≤ n * sz.bytes := Nat.mul_le_mul_right _ he
    rw [Nat.add_mul, hd, Nat.one_mul] at this; omega)
  rw [e] at h2; rw [h2]; exact h1

/-- Every entry of a table that lies in one chunk is in the image, and aligned if the table is. No enumeration. -/
theorem codeHas_tab {img : Image} {k : Word} {n : Nat} (sz : Size) (h : codeHas img k n = true)
    (hw : Nat.ble (k.toNat + n) (2 ^ 32) = true) (hn : Nat.beq (n % sz.bytes) 0 = true)
    (ha : Nat.beq (k.toNat % sz.bytes) 0 = true) :
    ∀ j < n, j % sz.bytes = 0 → codeHas img (BitVec.ofNat 32 j + k) sz.bytes = true ∧ (BitVec.ofNat 32 j + k).toNat % sz.bytes = 0 := by
  intro j hj hs
  have ha := Nat.eq_of_beq_eq_true ha
  have hw := Nat.le_of_ble_eq_true hw
  have hn := Nat.eq_of_beq_eq_true hn
  have hjn : j + sz.bytes ≤ n := by
    cases sz <;> simp only [Size.bytes] at * <;> omega
  have e : (BitVec.ofNat 32 j + k).toNat = j + k.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e]
  refine ⟨?_, by rw [Nat.add_mod, hs, ha]; simp⟩
  simp only [codeHas, List.any_eq_true, Region.covers, decide_eq_true_eq] at h ⊢
  obtain ⟨c, hc, h1, h2⟩ := h
  refine ⟨c, hc, ?_⟩
  rw [e]; constructor <;> omega

/-! ### Bit planes of a function of an index -/

/-- Bit `j` of the planes is the number `v`. -/
def eqBits (v j : Nat) : List Nat → Bool
  | [] => Nat.beq v 0
  | p :: ps => Nat.beq (Nat.land (Nat.shiftRight p j) 1) (v % 2) && eqBits (v / 2) j ps

theorem eqBits_val : ∀ (P : List Nat) (v j : Nat), eqBits v j P = true → val j P = v
  | [], v, j, h => by
    simp only [eqBits] at h
    have hv := Nat.eq_of_beq_eq_true h
    subst hv; rfl
  | p :: ps, v, j, h => by
    simp only [eqBits, Bool.and_eq_true] at h
    have h1 : (p >>> j) &&& 1 = v % 2 := Nat.eq_of_beq_eq_true h.1
    have h2 := eqBits_val ps _ _ h.2
    have h3 : (p.testBit j).toNat = v % 2 := by
      rw [Nat.toNat_testBit, ← h1, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    simp only [val, h2, h3]; omega

/-- The planes hold `F` on a stretch of indices. One stretch is one check of the kernel, so that what it keeps of the
numbers of one stretch is given back before the next. -/
theorem planes_part {F : Nat → Nat} {Pl : List Nat} {j0 m : Nat}
    (h : allB m (fun i => eqBits (F (j0 + i)) (j0 + i) Pl) = true) : ∀ i, i < m → val (j0 + i) Pl = F (j0 + i) :=
  fun i hi => eqBits_val Pl _ _ (allB_spec _ h i hi)

theorem upto_zero {Q : Nat → Prop} : ∀ j, j < 0 → Q j := fun _ h => absurd h (Nat.not_lt_zero _)
theorem upto_more {Q : Nat → Prop} {n m : Nat} (h : ∀ j, j < n → Q j) (h' : ∀ i, i < m → Q (n + i)) : ∀ j, j < n + m → Q j := by
  intro j hj
  by_cases hn : j < n
  · exact h j hn
  · have := h' (j - n) (by omega)
    rwa [show n + (j - n) = j by omega] at this
theorem part_of {p : Nat → Bool} {j0 m : Nat} (h : allB m (fun i => p (j0 + i)) = true) : ∀ i, i < m → p (j0 + i) = true :=
  fun i hi => allB_spec _ h i hi

/-! ### Blocks of a truth table -/

/-- `2 ^ o` bits of each table from bit `a` are the bits of the planes from bit `c`. `M` is `2 ^ 2 ^ o - 1`. -/
def eqSl (a c M : Nat) : List Nat → List Nat → Bool
  | z :: zs, p :: ps => Nat.beq (Nat.land (Nat.shiftRight z a) M) (Nat.land (Nat.shiftRight p c) M) && eqSl a c M zs ps
  | [], [] => true
  | _, _ => false

theorem eqSl_val {o : Nat} : ∀ (Z P : List Nat) (a c : Nat), eqSl a c (2 ^ 2 ^ o - 1) Z P = true →
    ∀ l, l < 2 ^ o → val (a + l) Z = val (c + l) P
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _, _ => by simp [eqSl] at h
  | _ :: _, [], _, _, h, _, _ => by simp [eqSl] at h
  | z :: zs, p :: ps, a, c, h, l, hl => by
    simp only [eqSl, Bool.and_eq_true] at h
    have h1 := Nat.eq_of_beq_eq_true h.1
    have h2 := eqSl_val zs ps a c h.2 l hl
    have h3 : z.testBit (a + l) = p.testBit (c + l) := by
      have := congrArg (fun x => Nat.testBit x l) h1
      simp only [tland, tshr, Nat.testBit_two_pow_sub_one, decide_eq_true hl, Bool.and_true] at this
      exact this
    simp only [val, h2, h3]

/-- Block `h` of the tables is the stretch of the planes that starts at `base h`, and that stretch is inside the planes. -/
def blkOk (o n : Nat) (base : Nat → Nat) (Z Pl : List Nat) (h : Nat) : Bool :=
  Nat.ble (base h + 2 ^ o) n && eqSl (h * 2 ^ o) (base h) (2 ^ 2 ^ o - 1) Z Pl

/-- Every table is below `2 ^ b`. -/
def allLtB (b : Nat) : List Nat → Bool
  | [] => true
  | z :: zs => Nat.blt z (2 ^ b) && allLtB b zs

theorem val_zero_of_lt {a b : Nat} (hab : b ≤ a) : ∀ Z, allLtB b Z = true → val a Z = 0
  | [], _ => rfl
  | z :: zs, h => by
    simp only [allLtB, Bool.and_eq_true, Nat.blt_eq] at h
    have hz : z.testBit a = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by omega) hab))
    simp [val, hz, val_zero_of_lt hab zs h.2]

/-- The block rule. The only input `t` is the whole assignment. In the blocks below `H` the value is `F` at an index that
starts at `base` of the block and runs with the low `o` bits; the tables are checked block by block against the planes of
`F`. Above `H` the tables are 0. -/
theorem TV.blk {a N o H n t : Nat} {Z Pl : List Nat} {F base : Nat → Nat}
    (ha : a < 2 ^ N) (hat : a / 2 ^ 0 % 2 ^ N = t)
    (hPl : ∀ j, j < n → val j Pl = F j)
    (hB : ∀ h, h < H → blkOk o n base Z Pl h = true)
    (hZ : allLtB (H * 2 ^ o) Z = true) :
    TV a Z (if t / 2 ^ o < H then F (base (t / 2 ^ o) + t % 2 ^ o) else 0) := by
  have e : t = a := by rw [← hat, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt ha]
  rw [e]
  show val a Z = _
  by_cases h : a / 2 ^ o < H
  · rw [ite_eq_left h]
    have hb := hB _ h
    simp only [blkOk, Bool.and_eq_true] at hb
    have h1 := Nat.le_of_ble_eq_true hb.1
    have hl : a % 2 ^ o < 2 ^ o := Nat.mod_lt _ (Nat.two_pow_pos o)
    have h2 := eqSl_val Z Pl _ _ hb.2 _ hl
    have e2 : a / 2 ^ o * 2 ^ o + a % 2 ^ o = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a (2 ^ o)
    rw [e2] at h2
    rw [h2]; exact hPl _ (by omega)
  · rw [ite_eq_right h]
    have h' : H ≤ a / 2 ^ o := Nat.le_of_not_lt h
    exact val_zero_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ h') (Nat.div_mul_le_self a (2 ^ o))) Z hZ

theorem ite_pos' {c : Prop} [Decidable c] (h : c) (x y : Nat) : (if c then x else y) = x := by simp [h]

/-- Values of `F` on a stretch as one number, 64 bits each: for the search, not for a proof. -/
def packVals (F : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | j, m + 1 => F j + 2 ^ 64 * packVals F (j + 1) m

/-! ### Reading an input bound from a fact about its high part -/

theorem shr_le {w : Nat} {x : BitVec w} {c n : Nat} (h : (x >>> c).toNat ≤ n) : x.toNat / 2 ^ c ≤ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h; exact h
theorem shr_lt {w : Nat} {x : BitVec w} {c n : Nat} (h : (x >>> c).toNat < n) : x.toNat / 2 ^ c < n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h; exact h

/-- A signed value as a number: negative values give 0. -/
theorem tn_toInt_toNat {w : Nat} (x : BitVec w) : x.toInt.toNat = if 2 * x.toNat < 2 ^ w then x.toNat else 0 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  by_cases h : 2 * x.toNat < 2 ^ w
  · simp only [ite_eq_left h]; omega
  · simp only [ite_eq_right h]; omega

theorem shr_ne_zero {x : BitVec 32} {c : Nat} (h : ¬ x >>> c = 0#32) : 1 ≤ x.toNat / 2 ^ c := by
  apply Nat.one_le_iff_ne_zero.2
  intro e; apply h; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, e]; rfl
theorem shr_ge {w : Nat} {x : BitVec w} {c n : Nat} (h : n ≤ (x >>> c).toNat) : n ≤ x.toNat / 2 ^ c := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h; exact h
theorem shr_gt {w : Nat} {x : BitVec w} {c n : Nat} (h : n < (x >>> c).toNat) : n < x.toNat / 2 ^ c := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h; exact h

theorem shr_eq {w : Nat} {x v : BitVec w} {c : Nat} (h : x >>> c = v) : x.toNat / 2 ^ c = v.toNat := by
  rw [← h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! Linear arithmetic takes a conditional value as an unknown: its two cases as implications. -/
theorem ite_imp_pos {α : Type} {c : Prop} [Decidable c] (a b : α) : c → (if c then a else b) = a := fun h => by simp [h]
theorem ite_imp_neg {α : Type} {c : Prop} [Decidable c] (a b : α) : ¬ c → (if c then a else b) = b := fun h => by simp [h]
theorem eq_ite_pos {α : Type} {c : Prop} [Decidable c] {t a b : α} (h : t = if c then a else b) : c → t = a := fun hc => h.trans (by simp [hc])
theorem eq_ite_neg {α : Type} {c : Prop} [Decidable c] {t a b : α} (h : t = if c then a else b) : ¬ c → t = b := fun hc => h.trans (by simp [hc])

/-! ### A signed value against a literal: both moved by `2 ^ (w - 1)`, as numbers -/

theorem tint_lt_lit {w : Nat} (hw : w ≠ 0) (x : BitVec w) (c : Int) (n : Nat) (h : c + ((2 ^ (w - 1) : Nat) : Int) = (n : Int)) :
    (x.toInt < c) = ((x.toNat + 2 ^ (w - 1)) % 2 ^ w < n) := by
  have e := sext_int hw x
  generalize (x.toNat + 2 ^ (w - 1)) % 2 ^ w = a at *
  generalize 2 ^ (w - 1) = p at *
  apply propext; omega
theorem tint_le_lit {w : Nat} (hw : w ≠ 0) (x : BitVec w) (c : Int) (n : Nat) (h : c + ((2 ^ (w - 1) : Nat) : Int) = (n : Int)) :
    (x.toInt ≤ c) = ((x.toNat + 2 ^ (w - 1)) % 2 ^ w ≤ n) := by
  have e := sext_int hw x
  generalize (x.toNat + 2 ^ (w - 1)) % 2 ^ w = a at *
  generalize 2 ^ (w - 1) = p at *
  apply propext; omega
theorem lit_lt_tint {w : Nat} (hw : w ≠ 0) (x : BitVec w) (c : Int) (n : Nat) (h : c + ((2 ^ (w - 1) : Nat) : Int) = (n : Int)) :
    (c < x.toInt) = (n < (x.toNat + 2 ^ (w - 1)) % 2 ^ w) := by
  have e := sext_int hw x
  generalize (x.toNat + 2 ^ (w - 1)) % 2 ^ w = a at *
  generalize 2 ^ (w - 1) = p at *
  apply propext; omega
theorem lit_le_tint {w : Nat} (hw : w ≠ 0) (x : BitVec w) (c : Int) (n : Nat) (h : c + ((2 ^ (w - 1) : Nat) : Int) = (n : Int)) :
    (c ≤ x.toInt) = (n ≤ (x.toNat + 2 ^ (w - 1)) % 2 ^ w) := by
  have e := sext_int hw x
  generalize (x.toNat + 2 ^ (w - 1)) % 2 ^ w = a at *
  generalize 2 ^ (w - 1) = p at *
  apply propext; omega

/-! ### Comparisons with literals that a bound of the term decides -/

theorem le_of_lb {c L t : Nat} (hc : Nat.ble c L = true) (h : L ≤ t) : c ≤ t := Nat.le_trans (Nat.le_of_ble_eq_true hc) h
theorem lt_of_lb {c L t : Nat} (hc : Nat.ble (c + 1) L = true) (h : L ≤ t) : c < t := Nat.le_trans (Nat.le_of_ble_eq_true hc) h
theorem not_le_of_lb {c L t : Nat} (hc : Nat.ble (c + 1) L = true) (h : L ≤ t) : ¬ t ≤ c := Nat.not_le.2 (lt_of_lb hc h)
theorem not_lt_of_lb {c L t : Nat} (hc : Nat.ble c L = true) (h : L ≤ t) : ¬ t < c := Nat.not_lt.2 (le_of_lb hc h)
theorem le_of_ub {c U t : Nat} (hc : Nat.ble U c = true) (h : t ≤ U) : t ≤ c := Nat.le_trans h (Nat.le_of_ble_eq_true hc)
theorem lt_of_ub {c U t : Nat} (hc : Nat.ble (U + 1) c = true) (h : t ≤ U) : t < c :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_le h) (Nat.le_of_ble_eq_true hc)
theorem not_le_of_ub {c U t : Nat} (hc : Nat.ble (U + 1) c = true) (h : t ≤ U) : ¬ c ≤ t := Nat.not_le.2 (lt_of_ub hc h)
theorem not_lt_of_ub {c U t : Nat} (hc : Nat.ble U c = true) (h : t ≤ U) : ¬ c < t := Nat.not_lt.2 (le_of_ub hc h)
theorem band_ff_l {x y : Bool} (h : x = false) : (x && y) = false := by subst h; rfl
theorem band_ff_r {x y : Bool} (h : y = false) : (x && y) = false := by subst h; cases x <;> rfl
theorem band_tt {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by subst hx hy; rfl
theorem bor_tt_l {x y : Bool} (h : x = true) : (x || y) = true := by subst h; rfl
theorem bor_tt_r {x y : Bool} (h : y = true) : (x || y) = true := by subst h; cases x <;> rfl
theorem bor_ff {x y : Bool} (hx : x = false) (hy : y = false) : (x || y) = false := by subst hx hy; rfl
theorem bnot_tt {x : Bool} (h : x = false) : (!x) = true := by subst h; rfl
theorem bnot_ff {x : Bool} (h : x = true) : (!x) = false := by subst h; rfl
theorem dec_tt' {p : Prop} [Decidable p] (h : p) : decide p = true := decide_eq_true h
theorem dec_ff' {p : Prop} [Decidable p] (h : ¬ p) : decide p = false := decide_eq_false h

/-! Upper bounds of a number from the bounds of its parts: lemmas only, so that the kernel checks each step at once. -/
theorem ub_eq {a b n : Nat} (h : a = b) (hb : b ≤ n) : a ≤ n := h ▸ hb
theorem ub_add {a b n m : Nat} (ha : a ≤ n) (hb : b ≤ m) : a + b ≤ n + m := Nat.add_le_add ha hb
theorem ub_mul {a b n m : Nat} (ha : a ≤ n) (hb : b ≤ m) : a * b ≤ n * m := Nat.mul_le_mul ha hb
theorem ub_mod_fit {a b n : Nat} (ha : a ≤ n) : a % b ≤ n := Nat.le_trans (Nat.mod_le a b) ha
theorem ub_mod {a b : Nat} (hb : Nat.blt 0 b = true) : a % b ≤ b - 1 :=
  Nat.le_sub_one_of_lt (Nat.mod_lt a (by simpa using hb))
theorem ub_div {a b n : Nat} (ha : a ≤ n) : a / b ≤ n / b := Nat.div_le_div_right ha
theorem ub_and_l {a b n : Nat} (ha : a ≤ n) : a &&& b ≤ n := Nat.le_trans Nat.and_le_left ha
theorem ub_and_r {a b n : Nat} (hb : b ≤ n) : a &&& b ≤ n := Nat.le_trans Nat.and_le_right hb
theorem ub_sub {a b n : Nat} (ha : a ≤ n) : a - b ≤ n := Nat.le_trans (Nat.sub_le a b) ha
theorem ub_lt {a n m : Nat} (ha : a ≤ n) (h : Nat.blt n m = true) : a < m := Nat.lt_of_le_of_lt ha (by simpa using h)
theorem ub_of_lt {a n : Nat} (h : a < n) : a ≤ n - 1 := Nat.le_sub_one_of_lt h

/-! ### The largest entry that an index with a stride can reach -/

theorem packed_le_step {img : Image} {k : Word} {len T : Nat} (h : Packed img k len T) (sz : Size) {i : Word} {n g r cnt B : Nat}
    (hi : i.toNat < n) (hs : i.toNat % g = r) (hn : Nat.ble n (g * cnt) = true) (hlen : Nat.ble (g * cnt + r + sz.bytes) (len + g) = true)
    (hB : ∀ e, e < cnt → Nat.ble (rdP T (g * e + r) sz.bytes) B = true) : (img.rom.read sz (i + k)).toNat ≤ B := by
  have hn := Nat.le_of_ble_eq_true hn
  have hlen := Nat.le_of_ble_eq_true hlen
  have hd := Nat.div_add_mod i.toNat g
  rw [hs] at hd
  have he : i.toNat / g < cnt := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hi hn)
  have h1 := Nat.le_of_ble_eq_true (hB _ he)
  have hm : g * (i.toNat / g) + g ≤ g * cnt := by
    have := Nat.mul_le_mul_left g he
    rwa [Nat.mul_succ] at this
  rw [hd] at h1
  have h2 := read_packed h sz i.toNat (by omega)
  rw [show BitVec.ofNat 32 i.toNat = i by simp] at h2
  rw [h2]; exact h1

/-! Upper bounds through a conditional value, as a sign extension is. -/
theorem ub_ite {c : Prop} [Decidable c] {a b n m : Nat} (ha : a ≤ n) (hb : b ≤ m) : (if c then a else b) ≤ max n m := by
  split
  · exact Nat.le_trans ha (Nat.le_max_left ..)
  · exact Nat.le_trans hb (Nat.le_max_right ..)
theorem ub_ite_no {c : Prop} [Decidable c] {a b n : Nat} (hc : ¬ c) (hb : b ≤ n) : (if c then a else b) ≤ n := by simp [hc, hb]
theorem no_and_l {p q : Prop} (h : ¬ p) : ¬ (p ∧ q) := fun x => h x.1
theorem no_and_r {p q : Prop} (h : ¬ q) : ¬ (p ∧ q) := fun x => h x.2

theorem word_ofNat_toNat (w : Nat) (x : BitVec w) : BitVec.ofNat w x.toNat = x := by simp

theorem low_and (a k : Nat) : (2 ^ k - 1) &&& a = a % 2 ^ k := by rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]

/-! An `or` of parts that share no bit is their sum: compilers write an index `piece * 64 + low` so. -/
theorem or_eq_sum {a b i : Nat} (ha : a % 2 ^ i = 0) (hb : b < 2 ^ i) : a ||| b = a + b := by
  have e : a = 2 ^ i * (a / 2 ^ i) := by have := Nat.div_add_mod a (2 ^ i); omega
  rw [e]; exact (Nat.two_pow_add_eq_or_of_lt hb _).symm
theorem or_eq_sum' {a b i : Nat} (ha : a < 2 ^ i) (hb : b % 2 ^ i = 0) : a ||| b = a + b := by
  rw [Nat.or_comm, Nat.add_comm]; exact or_eq_sum hb ha
theorem or_le_add (a : Nat) : ∀ b, a ||| b ≤ a + b := by
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro b
    by_cases h0 : a = 0
    · subst h0; simp
    · have h1 := ih (a / 2) (by omega) (b / 2)
      have h2 : (a ||| b) / 2 = a / 2 ||| b / 2 := Nat.or_div_two
      have h3 : (a ||| b) % 2 ≤ a % 2 + b % 2 := by
        have := @Nat.or_mod_two_eq_one a b
        omega
      omega
theorem ub_or {a b n m : Nat} (ha : a ≤ n) (hb : b ≤ m) : a ||| b ≤ n + m := Nat.le_trans (or_le_add a b) (Nat.add_le_add ha hb)

/-! Values of conditional terms, for the evaluation of a contract by bounds. -/
theorem ite_val_pos {α : Type} {c : Prop} [Decidable c] {a b v : α} (hc : c) (ha : a = v) : (if c then a else b) = v := by simp [hc, ha]
theorem ite_val_neg {α : Type} {c : Prop} [Decidable c] {a b v : α} (hc : ¬ c) (hb : b = v) : (if c then a else b) = v := by simp [hc, hb]
theorem ite_val_same {α : Type} {c : Prop} [Decidable c] {a b v : α} (ha : c → a = v) (hb : ¬ c → b = v) : (if c then a else b) = v := by
  by_cases h : c
  · simp [h, ha h]
  · simp [h, hb h]
theorem cond_val_tt {α : Type} {c : Bool} {a b v : α} (hc : c = true) (ha : a = v) : (bif c then a else b) = v := by subst hc ha; rfl
theorem cond_val_ff {α : Type} {c : Bool} {a b v : α} (hc : c = false) (hb : b = v) : (bif c then a else b) = v := by subst hc hb; rfl
theorem beq_val_tt {a b x y : Nat} (ha : a = x) (hb : b = y) (h : Nat.beq x y = true) : (a == b) = true := by
  subst ha hb; exact beq_iff_eq.2 (Nat.eq_of_beq_eq_true h)
theorem beq_val_ff {a b x y : Nat} (ha : a = x) (hb : b = y) (h : Nat.beq x y = false) : (a == b) = false := by
  subst ha hb; exact beq_eq_false_iff_ne.2 (fun e => by subst e; rw [Nat.beq_refl] at h; cases h)
theorem any_nil_val {α : Type} (f : α → Bool) : List.any [] f = false := rfl
theorem any_cons_val {α : Type} (f : α → Bool) (x : α) (xs : List α) : List.any (x :: xs) f = (f x || List.any xs f) := rfl

end CortexM.Prove
