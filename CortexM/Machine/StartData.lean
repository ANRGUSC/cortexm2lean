import CortexM.Machine.AnyData
import CortexM.Machine.Entry
/-!
The claim from the image's start data: `MeetsContractAnyData` with one more premise, and nothing else.

`MeetsContract` fixes the writable ranges that the code of one function reaches (`image.data`), so its premise differs
from function to function. `MeetsContractStartData img d` fixes the list `d` instead. The tool writes that list into every
image module as `startData`: every writable section of the ELF, whole, whatever the function reaches. A theorem
`MeetsContractStartData image startData signature contract` is labelled `start-data`.

The theorem speaks about a call in a state where the image's writable memory is as the ELF sets it. It says nothing about
other start states, nothing shows that a caller is in such a state, and a function that changes this memory leaves the
premise false for the next call.
-/
namespace CortexM.Machine
open CC2Lean

/-- The one premise: every chunk of `d` holds its bytes. -/
def StartData (d : List Chunk) (s : State) : Prop :=
  ∀ c ∈ d, ∀ j < c.size, s.mem (c.base + BitVec.ofNat 32 j) = c.byte j

/-- `MeetsContractAnyData` for the entry states in which `d` holds its start values. -/
def MeetsContractStartData (img : Image) (d : List Chunk) (g : Signature) (c : Contract) : Prop :=
  ∀ (i : In) (l : Layout) (s : State), c.pre i = true → Fits img g i l → EntryAnyData img g i l s → StartData d s →
    ∃ n s', run (callConfig img g i l) l.ret n s = .done s' ∧ Exit img g c i l s s'

/-- Without the premise it is the claim for any data, word for word. -/
theorem startData_nil {img g c} : MeetsContractStartData img [] g c ↔ MeetsContractAnyData img g c :=
  ⟨fun h i l s hp hf he => h i l s hp hf he (fun _ hc => nomatch hc), fun h i l s hp hf he _ => h i l s hp hf he⟩

/-- The claim for any data gives the claim from any start data. -/
theorem MeetsContractAnyData.startData {img g c} (d : List Chunk) (h : MeetsContractAnyData img g c) :
    MeetsContractStartData img d g c :=
  fun i l s hp hf he _ => h i l s hp hf he

/-- A longer list is a stronger premise, so the theorem with it says less. -/
theorem MeetsContractStartData.mono {img g c} {d d' : List Chunk} (hd : ∀ x ∈ d, x ∈ d') (h : MeetsContractStartData img d g c) :
    MeetsContractStartData img d' g c :=
  fun i l s hp hf he hs => h i l s hp hf he (fun x hx => hs x (hd x hx))

/-! ### From the ranges that a function reaches to all start data -/

/-- Byte `i` of the chunk as a number. -/
def Chunk.nat (c : Chunk) (i : Nat) : Nat :=
  (c.blocks.getD (i / blockBytes) 0 >>> (8 * (i % blockBytes))) % 256

theorem Chunk.byte_nat (c : Chunk) (i : Nat) : c.byte i = BitVec.ofNat 8 (c.nat i) := by
  apply BitVec.eq_of_toNat_eq
  simp [Chunk.byte, Chunk.nat]

/-- Beyond its stored blocks a chunk is zero. -/
theorem Chunk.nat_zero {c : Chunk} {i : Nat} (h : blockBytes * c.blocks.length ≤ i) : c.nat i = 0 := by
  have hl : c.blocks.length ≤ i / blockBytes := (Nat.le_div_iff_mul_le (by decide)).2 (by rw [Nat.mul_comm]; exact h)
  simp [Chunk.nat, List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]

def everyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && everyBelow n p

theorem everyBelow_spec {p : Nat → Bool} : ∀ n, everyBelow n p = true → ∀ k < n, p k = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [everyBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact everyBelow_spec n h.2 k hk
    · exact h.1

/-- Byte `j` of `c` lies in a chunk of `d`, with the same value. -/
def byteIn (d : List Chunk) (c : Chunk) (j : Nat) : Bool :=
  d.any fun e => decide (e.base.toNat ≤ c.base.toNat + j ∧ c.base.toNat + j < e.base.toNat + e.size) &&
    Nat.beq (e.nat (c.base.toNat + j - e.base.toNat)) (c.nat j)

/-- The bytes of `c` from `n` on lie in one chunk of `d` that has no stored block, so is all zeros. -/
def zeroIn (d : List Chunk) (c : Chunk) (n : Nat) : Bool :=
  d.any fun e => e.blocks.isEmpty && decide (e.base.toNat ≤ c.base.toNat + n ∧ c.base.toNat + c.size ≤ e.base.toNat + e.size)

/-- The bytes of a chunk that its blocks store. The rest is zero. -/
def Chunk.stored (c : Chunk) : Nat := min c.size (blockBytes * c.blocks.length)

/-- Two numbers with the same low `m` bytes have each of these bytes in common. -/
theorem byte_of_mod_eq {a b m r : Nat} (h : a % 2 ^ (8 * m) = b % 2 ^ (8 * m)) (hr : r < m) :
    (a >>> (8 * r)) % 256 = (b >>> (8 * r)) % 256 := by
  have key : ∀ x : Nat, (x >>> (8 * r)) % 256 = ((x % 2 ^ (8 * m)) >>> (8 * r)) % 256 := by
    intro x
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hi : i < 8
    · have : 8 * r + i < 8 * m := by omega
      simp [hi, this]
    · simp [hi]
  rw [key a, key b, h]

/-- The first `p` bytes of `c` are those of `e` from its block `q` on, compared block by block as numbers. -/
def blockEq (c e : Chunk) (q p : Nat) : Bool :=
  everyBelow ((p + (blockBytes - 1)) / blockBytes) fun k =>
    Nat.beq (c.blocks.getD k 0 % 2 ^ (8 * min blockBytes (p - blockBytes * k)))
      (e.blocks.getD (q + k) 0 % 2 ^ (8 * min blockBytes (p - blockBytes * k)))

theorem blockEq_spec {c e : Chunk} {q p : Nat} (h : blockEq c e q p = true) (j : Nat) (hj : j < p) :
    e.nat (blockBytes * q + j) = c.nat j := by
  have hk : j / blockBytes < (p + (blockBytes - 1)) / blockBytes := by
    simp only [blockBytes] at *; omega
  have this : c.blocks.getD (j / blockBytes) 0 % 2 ^ (8 * min blockBytes (p - blockBytes * (j / blockBytes))) =
      e.blocks.getD (q + j / blockBytes) 0 % 2 ^ (8 * min blockBytes (p - blockBytes * (j / blockBytes))) :=
    Nat.eq_of_beq_eq_true (everyBelow_spec _ h _ hk)
  have h1 : (blockBytes * q + j) / blockBytes = q + j / blockBytes := by simp only [blockBytes]; omega
  have h2 : (blockBytes * q + j) % blockBytes = j % blockBytes := by simp only [blockBytes]; omega
  have hr : j % blockBytes < min blockBytes (p - blockBytes * (j / blockBytes)) :=
    Nat.lt_min.2 ⟨by simp only [blockBytes]; omega, by simp only [blockBytes]; omega⟩
  simp only [Chunk.nat, h1, h2]
  exact (byte_of_mod_eq this hr).symm

/-- A chunk of `d` that holds the first byte of `c` a whole number of blocks after its own first byte. -/
def homeChunk (d : List Chunk) (c : Chunk) : Option Chunk :=
  d.find? fun e => decide (e.base.toNat ≤ c.base.toNat ∧ c.base.toNat < e.base.toNat + e.size ∧
    (c.base.toNat - e.base.toNat) % blockBytes = 0)

/-- So many of the stored bytes of `c` lie in its `homeChunk` with the same values. They are compared block by block. -/
def frontBytes (d : List Chunk) (c : Chunk) : Nat :=
  match homeChunk d c with
  | some e =>
    if blockEq c e ((c.base.toNat - e.base.toNat) / blockBytes) (min c.stored (e.base.toNat + e.size - c.base.toNat)) = true
    then min c.stored (e.base.toNat + e.size - c.base.toNat) else 0
  | none => 0

theorem frontBytes_spec {d : List Chunk} {c : Chunk} {j : Nat} (hj : j < frontBytes d c) :
    ∃ e ∈ d, e.base.toNat ≤ c.base.toNat + j ∧ c.base.toNat + j < e.base.toNat + e.size ∧
      e.nat (c.base.toNat + j - e.base.toNat) = c.nat j := by
  unfold frontBytes at hj
  split at hj
  next e hh =>
    split at hj
    next hb =>
      have hm := List.mem_of_find?_eq_some hh
      have hp := List.find?_some hh
      simp only [decide_eq_true_eq] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      have hj2 := (Nat.lt_min.1 hj).2
      have e1 : c.base.toNat + j - e.base.toNat = blockBytes * ((c.base.toNat - e.base.toNat) / blockBytes) + j := by
        simp only [blockBytes] at *; omega
      exact ⟨e, hm, by omega, by omega, by rw [e1]; exact blockEq_spec hb j hj⟩
    next => exact absurd hj (Nat.not_lt_zero _)
  next => exact absurd hj (Nat.not_lt_zero _)

/-- Every byte of every chunk of `a` lies in a chunk of `d`, with the same value. Stored bytes at the front of a chunk are
compared block by block where the chunk starts a whole number of blocks into a chunk of `d`, the other stored bytes one by
one, and the zeros after them by their bounds. -/
def within (a d : List Chunk) : Bool :=
  a.all fun c => everyBelow (c.stored - frontBytes d c) (fun j => byteIn d c (frontBytes d c + j)) &&
    (decide (c.size ≤ c.stored) || zeroIn d c c.stored)

theorem within_spec {a d : List Chunk} (h : within a d = true) (c : Chunk) (hc : c ∈ a) (j : Nat) (hj : j < c.size) :
    ∃ e ∈ d, ∃ k < e.size, e.base + BitVec.ofNat 32 k = c.base + BitVec.ofNat 32 j ∧ e.byte k = c.byte j := by
  have h := List.all_eq_true.1 h c hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hb, hz⟩ := h
  have addr : ∀ e : Chunk, e.base.toNat ≤ c.base.toNat + j →
      e.base + BitVec.ofNat 32 (c.base.toNat + j - e.base.toNat) = c.base + BitVec.ofNat 32 j := by
    intro e he
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
    congr 1; omega
  by_cases hs : j < c.stored
  · by_cases hf : j < frontBytes d c
    · obtain ⟨e, he, h1, h2, h3⟩ := frontBytes_spec hf
      refine ⟨e, he, c.base.toNat + j - e.base.toNat, by omega, addr e h1, ?_⟩
      rw [Chunk.byte_nat, Chunk.byte_nat, h3]
    · have this : byteIn d c (frontBytes d c + (j - frontBytes d c)) = true := everyBelow_spec _ hb (j - frontBytes d c) (by omega)
      rw [show frontBytes d c + (j - frontBytes d c) = j by omega] at this
      simp only [byteIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
      obtain ⟨e, he, ⟨h1, h2⟩, h3⟩ := this
      refine ⟨e, he, c.base.toNat + j - e.base.toNat, by omega, addr e h1, ?_⟩
      rw [Chunk.byte_nat, Chunk.byte_nat, Nat.eq_of_beq_eq_true h3]
  · have hst : blockBytes * c.blocks.length ≤ j := by
      simp only [Chunk.stored] at hs; omega
    rcases hz with hz | hz
    · omega
    · simp only [zeroIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hz
      obtain ⟨e, he, hn, h1, h2⟩ := hz
      have h1 : e.base.toNat ≤ c.base.toNat + j := by simp only [Chunk.stored] at h1; omega
      refine ⟨e, he, c.base.toNat + j - e.base.toNat, by omega, addr e h1, ?_⟩
      rw [Chunk.byte_nat, Chunk.byte_nat, Chunk.nat_zero hst, Chunk.nat_zero (by simp [hn])]

/-- The claim from the ranges that the function reaches gives the claim from every list that holds them. -/
theorem MeetsContract.startData {img : Image} {d : List Chunk} {g c} (hw : within img.data d = true) (h : MeetsContract img g c) :
    MeetsContractStartData img d g c :=
  fun i l s hp hf he hs => h i l s hp hf (entry_iff.2 ⟨he, fun x hx j hj => by
    obtain ⟨e, he', k, hk, ha, hb⟩ := within_spec hw x hx j hj
    rw [← ha, hs e he' k hk, hb]⟩)

/-! ### The premises can be met -/

/-- Some intended input fits into memory beside the image and beside all of `d`: `Fits` for the image whose writable data
is `d` keeps stack and regions apart from every chunk of `d`, also from bytes that the function never reaches. -/
def CallableStartData (img : Image) (d : List Chunk) (g : Signature) (c : Contract) : Prop :=
  ∃ i l, c.pre i = true ∧ Fits img g i l ∧ Fits { img with data := d } g i l

theorem CallableStartData.callable {img d g c} (h : CallableStartData img d g c) : Callable img g c :=
  let ⟨i, l, hc, hf, _⟩ := h; ⟨i, l, hc, hf⟩

/-- Then there is an entry state to which a `MeetsContractStartData` applies. -/
theorem CallableStartData.entry {img d g c} (h : CallableStartData img d g c) :
    ∃ i l s, c.pre i = true ∧ Fits img g i l ∧ EntryAnyData img g i l s ∧ StartData d s := by
  obtain ⟨i, l, hc, hf, hf'⟩ := h
  obtain ⟨he, hd⟩ := entry_iff.1 (entryState_entry hf' (fun _ => 0) {} (fun _ => 0))
  exact ⟨i, l, _, hc, hf, ⟨he.1, he.2, he.3, he.4, he.5, he.6, he.7⟩, hd⟩

end CortexM.Machine
