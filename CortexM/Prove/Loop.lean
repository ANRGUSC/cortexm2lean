import CortexM.Prove.Rules
/-!
Loops whose number of iterations is not known.

`count_up` is the only induction: a statement about the state after `i` iterations holds for every `i` if one iteration leads from
`i` to `i + 1` or out of the loop, and `i + 1` doesn't wrap. No bound on the iterations is a parameter: that `i + 1` doesn't wrap is
shown in every iteration, from what holds at the head of the loop.

What a loop has stored so far is `fill off n g f`: from `off` on, `n` bytes given by a function of the index, and `f` elsewhere.
-/
namespace CortexM.Prove
open CortexM.Machine

theorem count_up {S : Word → Prop} (h : ∀ i, (i.toNat + 1 < 4294967296 → S (i + 1#32)) → S i) : S 0#32 := by
  have key : ∀ k, ∀ i : Word, 2 ^ 32 - i.toNat ≤ k → S i := by
    intro k
    induction k with
    | zero => intro i hi; have := i.isLt; omega
    | succ k ih =>
      intro i hi
      refine h i fun hw => ih _ ?_
      have e : (i + 1#32).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hw
      omega
  exact key _ _ (Nat.le_refl _)

/-- What is known at the next arrival at `head` while the run stays in the loop, `head` to `last`. A definition of its own, so that nothing
takes it for a fact about the inputs. -/
def Again (_head _last : Nat) (p : Prop) : Prop := p

/-! ### Contents that a loop leaves -/

/-- `n` bytes from `off` on are `g 0`, `g 1`, .., the others as in `f`. -/
def fill (off n : Nat) (g : Nat → Byte) (f : Nat → Byte) (j : Nat) : Byte := if off ≤ j ∧ j < off + n then g (j - off) else f j

/-- Bytes of a sequence of values of `s` bytes each. -/
def gen (s : Nat) (v : Word → Word) (k : Nat) : Byte := (v (BitVec.ofNat 32 (k / s))).extractLsb' (8 * (k % s)) 8

theorem ofNat_toNat (x : Word) : BitVec.ofNat 32 x.toNat = x := by simp
theorem ofNat_of_eq {x : Word} {n : Nat} (h : x.toNat = n) : BitVec.ofNat 32 n = x := by rw [← h]; exact ofNat_toNat x

theorem gen_at {s k n : Nat} {v : Word → Word} {i : Word} (hk : k < s) (hn : n = s * i.toNat + k) :
    gen s v n = (v i).extractLsb' (8 * k) 8 := by
  have h1 : n / s = i.toNat := by rw [hn, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
  have h2 : n % s = k := by rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  simp only [gen, h1, h2, ofNat_toNat]
theorem gen_one {n : Nat} {v : Word → Word} : gen 1 v n = (v (BitVec.ofNat 32 n)).extractLsb' 0 8 := by
  simp [gen, Nat.mod_one]

theorem fill_in {off n j : Nat} {g f : Nat → Byte} (h : off ≤ j ∧ j < off + n) : fill off n g f j = g (j - off) := ite_eq_left h
theorem fill_out {off n j : Nat} {g f : Nat → Byte} (h : j < off ∨ off + n ≤ j) : fill off n g f j = f j := ite_eq_right (by omega)

/-- The store of iteration `i` makes the filled part longer by one value. -/
theorem fill_store {off s o : Nat} {i w : Word} {sz : Size} {v : Word → Word} {f : Nat → Byte} (hs : sz.bytes = s) (hv : w = v i)
    (ho : o = off + s * i.toNat) (hi : i.toNat + 1 < 4294967296) (j : Nat) :
    (Mm.wr o sz w (.base (fill off (s * i.toNat) (gen s v) f))).get j = (Mm.base (fill off (s * (i + 1#32).toNat) (gen s v) f)).get j := by
  have e : (i + 1#32).toNat = i.toNat + 1 := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hi
  subst hv
  simp only [Mm.get, e, hs, Nat.mul_add, Nat.mul_one]
  by_cases h1 : o ≤ j ∧ j < o + s
  · rw [ite_eq_left h1, fill_in (by omega), gen_at (k := j - o) (i := i) (by omega) (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : off ≤ j ∧ j < off + s * i.toNat
    · rw [fill_in h2, fill_in (by omega)]
    · rw [fill_out (by omega), fill_out (by omega)]

theorem fill_zero {off n : Nat} {g f : Nat → Byte} (h : n = 0) (j : Nat) : f j = fill off n g f j := by
  subst h; exact (fill_out (by omega)).symm

/-! ### Loads -/

theorem load_same_get {m m' : Mm} {sz : Size} {off : Nat} {x : Word} (h : ∀ j < sz.bytes, m.get (off + j) = m'.get (off + j)) (hx : m'.load sz off = x) :
    m.load sz off = x := by
  rw [Mm.load_eq] at *; rw [← hx]; exact rdf_congr h
theorem fill_skip {off n o : Nat} {g : Nat → Byte} {m : Mm} {sz : Size} {x : Word} (h : off + n ≤ o ∨ o + sz.bytes ≤ off) (hx : m.load sz o = x) :
    (Mm.base (fill off n g m.get)).load sz o = x :=
  load_same_get (fun j hj => fill_out (by omega)) hx
/-- A whole value that the loop has stored, `i` values from the start. -/
theorem fill_load {off n o s : Nat} {i : Word} {v : Word → Word} {f : Nat → Byte} {sz : Size} (hs : sz.bytes = s) (hi : o = off + s * i.toNat)
    (hn : s * i.toNat + s ≤ n) : (Mm.base (fill off n (gen s v) f)).load sz o = sz.trunc (v i) := by
  have e : ∀ j < sz.bytes, (Mm.base (fill off n (gen s v) f)).get (o + j) = (Mm.wr o sz (v i) (.base f)).get (o + j) := by
    intro j hj
    simp only [Mm.get]
    rw [ite_eq_left (by omega), fill_in (by omega), gen_at (k := j) (i := i) (by omega) (by omega)]
    congr 2; omega
  rw [Mm.load_eq, rdf_congr e, rdf_wr_same]
/-- A byte that may or may not be in the filled part. -/
theorem fill_ite {off n o : Nat} {i : Word} {v : Word → Word} {m : Mm} {x : Word}
    (hi : off ≤ o ∧ o < off + n → o = off + i.toNat) (hx : m.load .b o = x) :
    (Mm.base (fill off n (gen 1 v) m.get)).load .b o = if off ≤ o ∧ o < off + n then Size.b.trunc (v i) else x := by
  split
  · rename_i h; exact fill_load rfl (by have := hi h; omega) (by have := hi h; omega)
  · rename_i h; exact fill_skip (by simp only [Size.bytes]; omega) hx

/-! ### Contents that agree -/

def Same : List Mm → List Mm → Prop
  | [], [] => True
  | a :: as, b :: bs => (∀ j, a.get j = b.get j) ∧ Same as bs
  | _, _ => False

theorem Same.len : ∀ {A B}, Same A B → A.length = B.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [Same.len h.2]
theorem Same.get : ∀ {A B} (_ : Same A B) (k : Nat) (h1 : k < A.length) (h2 : k < B.length) (j : Nat), A[k].get j = B[k].get j
  | _ :: _, _ :: _, h, 0, _, _, j => h.1 j
  | _ :: _, _ :: _, h, k + 1, h1, h2, j => Same.get h.2 k (by simpa using h1) (by simpa using h2) j

/-- Memory contents count only by their bytes. -/
theorem WP.same {E : Env} {G r pc f it C C' Q} (hC : Same C C') (h : WP E G r pc f it C' Q) : WP E G r pc f it C Q := by
  intro m hm
  refine h m ⟨by rw [← hC.len]; exact hm.len, fun k hk j hj => ?_, hm.rest⟩
  rw [hm.seg k hk j hj]
  exact hC.get k (by rw [hm.len]; exact hk) _ j
theorem WP.conv {E : Env} {G r r' pc f it C C' Q} (hr : r = r') (hC : Same C C') (h : WP E G r' pc f it C' Q) : WP E G r pc f it C Q := by
  subst hr; exact h.same hC

theorem regs_congr {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Word}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7)
    (h8 : a8 = b8) (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11) (h12 : a12 = b12) (h13 : a13 = b13) (h14 : a14 = b14) (h15 : a15 = b15) :
    regs a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 = regs b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15; rfl

end CortexM.Prove
