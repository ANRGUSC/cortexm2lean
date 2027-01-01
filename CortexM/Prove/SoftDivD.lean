import CortexM.Prove.SoftDivA
namespace CortexM.Prove
open CortexM.Machine
set_option Elab.async false
run_cmd Lean.logInfo s!"CLOCK 1 {← IO.monoMsNow}"
theorem divides {d n : Nat} {D N : Word} (hD : D.toNat = d) (hN : N.toNat = n) (hd : 0 < d) {r2 r3 r4 r5 r6 s0 s1 s2 : Word} {f : Flags} :
    Gives (n / d) (n % d) (0x6#32, ⟨N, D, r2, r3, r4, r5, r6, s0, s1, s2, f⟩) := by sorry
/-! ### The call -/

variable {E : Env} {img : Image} {G : List Seg} {C : List Mm} {Q : (Reg → Word) → List Mm → Prop}

run_cmd Lean.logInfo s!"CLOCK 2 {← IO.monoMsNow}"
set_option maxHeartbeats 1000000 in
/-- A call of the routine at `t` with a divisor that isn't 0. `o` is the offset of the stack pointer in its segment `j`, less the 32 bytes that
the routine uses. The rest of the run may use only what the routine promises: quotient, remainder and the saved registers. -/
theorem WP.udiv32 (hE : E.Ok img G) {t : Word} (hc : HasCode img t udivCode) {j o : Nat} {g : Seg} {c : Mm} {n d a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 sp lr a15 ret : Word}
    {f : Flags} (hd : d ≠ 0#32) (hG : G[j]? = some g) (hC : C[j]? = some c) (hsp : sp = g.at (o + 32)) (room : o + 32 ≤ g.2)
    (align : (g.1.toNat + o) % 4 = 0) (hlr : lr.getLsbD 0 = true) (hret : lr &&& 0xFFFFFFFE#32 = ret)
    (h : ∀ (r2 r3 w0 w1 w2 : Word) (f : Flags), WP E G (regs (n / d) (n % d) r2 r3 a4 a5 a6 a7 a8 a9 a10 a11 a12 sp lr a15) ret f 0
      (C.set j (.wr (o + 8) .w w2 (.wr (o + 4) .w w1 (.wr o .w w0
        (.wr (o + 28) .w lr (.wr (o + 24) .w a7 (.wr (o + 20) .w a6 (.wr (o + 16) .w a5 (.wr (o + 12) .w a4 c))))))))) Q) :
    WP E G (regs n d a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 sp lr a15) t f 0 C Q := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hC
  have at0 : ∀ k i, udivCode[k]? = some (some i) → instr img (t + BitVec.ofNat 32 (2 * k)) = some (i, 2) := hc
  have hdp : 0 < d.toNat := by
    rcases Nat.eq_zero_or_pos d.toNat with e | e
    · exact absurd (BitVec.eq_of_toNat_eq e) hd
    · exact e
  have step : ∀ k i, udivCode[k]? = some (some i) → ∀ p, p = BitVec.ofNat 32 (2 * k) → instr img (t + p) = some (i, 2) := fun k i hi p hp => hp ▸ at0 k i hi
  have next : ∀ p : Word, t + p + 2 = t + (p + 2) := fun p => BitVec.add_assoc ..
  have off : ∀ (x : Nat) (y : Word), g.at (o + x) + y = g.at o + (BitVec.ofNat 32 x + y) := fun x y => by
    simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc]
  have hCj : ∀ m : Mm, (C.set j m)[j]? = some m := fun m => by simp [hj]
  -- prologue
  suffices main : WP E G (regs n d a2 a3 a4 a5 a6 (g.at o + 24#32) a8 a9 a10 a11 a12 (g.at o) lr a15) (t + 6#32) f 0
      (C.set j (wrl C[j] (o + 12) [a4, a5, a6, a7, lr])) Q by
    have i0 := step 0 _ rfl 0#32 rfl
    rw [BitVec.add_zero] at i0
    refine WP.ex hE i0 (EX.stm hE hG hC (off := o + 12) ?_ (by simp only [List.length_cons, List.length_nil]; omega) (by omega) ?_)
    · show sp - 20#32 = _
      rw [hsp, BitVec.sub_eq_add_neg, off]; simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc]; rfl
    simp only [↓reduceIte, mwb, List.length_cons, List.length_nil, List.map]
    rw [upd13, show t + 2 = t + 2#32 from rfl]
    refine WP.ex hE (step 1 _ rfl 2#32 rfl) (EX.alu ?_)
    show WP E G (upd _ 7 (sp - 20#32 + 12#32)) _ f _ _ _
    rw [upd7, show t + 2#32 + 2 = t + 4#32 from BitVec.add_assoc ..]
    refine WP.ex hE (i := .addSp 4294967284#32) (len := 2) (step 2 _ rfl 4#32 rfl) (EX.addSp ?_)
    show WP E G (upd _ 13 (sp - 20#32 + 4294967284#32)) _ _ _ _ _
    rw [upd13, show t + 4#32 + 2 = t + 6#32 from BitVec.add_assoc ..]
    have e1 : sp - 20#32 + 12#32 = g.at o + 24#32 := by
      rw [hsp, BitVec.sub_eq_add_neg, BitVec.add_assoc, off]; rfl
    have e2 : sp - 20#32 + 4294967284#32 = g.at o := by
      rw [hsp, BitVec.sub_eq_add_neg, BitVec.add_assoc, off]; exact BitVec.add_zero _
    rw [e1, e2]
    exact main
  -- the routine
  generalize hc' : wrl C[j] (o + 12) [a4, a5, a6, a7, lr] = c'
  obtain ⟨p, s', hp, hT, hq, hr⟩ := divides (D := d) (N := n) rfl rfl hdp (r2 := a2) (r3 := a3) (r4 := a4) (r5 := a5) (r6 := a6)
    (s0 := c'.load .w o) (s1 := c'.load .w (o + 4)) (s2 := c'.load .w (o + 8)) (f := f)
  have F : Frame G C j g o (g.at o) := ⟨hG, hj, rfl, by omega, align⟩
  refine WP.same (same_set (slots_same (o := o) ⟨n, d, a2, a3, a4, a5, a6, _, _, _, f⟩ rfl rfl rfl)) ?_
  refine To.sound hE F hc hT ?_
  have hq' : s'.r0 = n / d := BitVec.eq_of_toNat_eq (by rw [hq]; exact (BitVec.toNat_udiv ..).symm)
  have hr' : s'.r1 = n % d := BitVec.eq_of_toNat_eq (by rw [hr]; exact (BitVec.toNat_umod ..).symm)
  -- the saved registers are above the three words
  have ld : ∀ x, 12 ≤ x → (s'.mem o c').load .w (o + x) = c'.load .w (o + x) := fun x hx => by
    rw [Mm.load_eq, Mm.load_eq, Small.mem, rdf_wr_ne (by simp only [Size.bytes]; omega), rdf_wr_ne (by simp only [Size.bytes]; omega), rdf_wr_ne (by simp only [Size.bytes]; omega)]
  have at_ : ∀ (x : Nat) (v : Word) (m : Mm), (Mm.wr x .w v m).load .w x = v := fun x v m => by rw [Mm.load_eq]; exact rdf_wr_same ..
  have ne_ : ∀ (x y : Nat) (v : Word) (m : Mm), x + 4 ≤ y ∨ y + 4 ≤ x → (Mm.wr x .w v m).load .w y = m.load .w y := fun x y v m hxy => by
    rw [Mm.load_eq, Mm.load_eq]; exact rdf_wr_ne hxy
  have hw : c' = .wr (o + 28) .w lr (.wr (o + 24) .w a7 (.wr (o + 20) .w a6 (.wr (o + 16) .w a5 (.wr (o + 12) .w a4 C[j])))) := hc'.symm
  have l4 : (s'.mem o c').load .w (o + 12) = a4 := by
    rw [ld _ (by omega), hw, ne_ _ _ _ _ (by omega), ne_ _ _ _ _ (by omega), ne_ _ _ _ _ (by omega), ne_ _ _ _ _ (by omega), at_]
  have l5 : (s'.mem o c').load .w (o + 16) = a5 := by
    rw [ld _ (by omega), hw, ne_ _ _ _ _ (by omega), ne_ _ _ _ _ (by omega), ne_ _ _ _ _ (by omega), at_]
  have l6 : (s'.mem o c').load .w (o + 20) = a6 := by
    rw [ld _ (by omega), hw, ne_ _ _ _ _ (by omega), ne_ _ _ _ _ (by omega), at_]
  have l7 : (s'.mem o c').load .w (o + 24) = a7 := by rw [ld _ (by omega), hw, ne_ _ _ _ _ (by omega), at_]
  have l14 : (s'.mem o c').load .w (o + 28) = lr := by rw [ld _ (by omega), hw, at_]
  -- epilogue, the same at each of the three ends
  have out : ∀ p : Word, instr img (t + p) = some (.addSp 12#32, 2) → instr img (t + (p + 2)) = some (.ldm 13 true false [4, 5, 6, 7] true, 2) →
      WP E G (s'.regs (g.at o + 24#32) a8 a9 a10 a11 a12 (g.at o) lr a15) (t + p) s'.f 0 (C.set j (s'.mem o c')) Q := by
    intro p i1 i2
    refine WP.ex hE i1 (EX.addSp ?_)
    rw [next, Small.regs]
    show WP E G (upd _ 13 (g.at o + 12#32)) _ _ _ _ _
    rw [upd13]
    have e : g.at o + 12#32 = g.at (o + 12) := by simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc]
    rw [e]
    refine WP.ex hE i2 (EX.ldmPc hE hG (hCj _) (off := o + 12) (v := lr) (t := ret) rfl (by simp only [List.length_cons, List.length_nil]; omega) (by omega) l14 hlr hret ?_)
    simp only [↓reduceIte, updl, mwb, Bool.false_eq_true, List.length_cons, List.length_nil]
    show WP E G (upd (upd (upd (upd (upd _ 4 ((s'.mem o c').load .w (o + 12))) 5 ((s'.mem o c').load .w (o + 16))) 6 ((s'.mem o c').load .w (o + 20))) 7
      ((s'.mem o c').load .w (o + 24))) 13 (g.at (o + 12) + 20#32)) _ _ _ _ _
    rw [l4, l5, l6, l7, upd4, upd5, upd6, upd7, upd13, hq', hr', hw, show g.at (o + 12) + 20#32 = sp by
      rw [hsp]; simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc]; rfl]
    exact h _ _ _ _ _ _
  rcases hp with rfl | rfl | rfl
  · exact out _ (step 8 _ rfl _ rfl) (step 9 _ rfl _ rfl)
  · exact out _ (step 63 _ rfl _ rfl) (step 64 _ rfl _ rfl)
  · exact out _ (step 161 _ rfl _ rfl) (step 162 _ rfl _ rfl)

/-! ### For the executor -/

/-- The image has `code` from `t` on, as a computation for the kernel. -/
def checkCode (img : Image) (t : Word) : Nat → List (Option Instr) → Bool
  | _, [] => true
  | k, x :: xs => (match x with | none => true | some i => decide (instr img (t + BitVec.ofNat 32 (2 * k)) = some (i, 2))) && checkCode img t (k + 1) xs

run_cmd Lean.logInfo s!"CLOCK 3 {← IO.monoMsNow}"
theorem hasCode_of {img : Image} {t : Word} {code : List (Option Instr)} (h : checkCode img t 0 code = true) : HasCode img t code := by
  have key : ∀ (code : List (Option Instr)) (b : Nat), checkCode img t b code = true → ∀ k i, code[k]? = some (some i) →
      instr img (t + BitVec.ofNat 32 (2 * (b + k))) = some (i, 2) := by
    intro code
    induction code with
    | nil => intro b _ k i hi; simp at hi
    | cons x xs ih =>
      intro b hb k i hi
      simp only [checkCode, Bool.and_eq_true] at hb
      cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; simpa using hb.1
      | succ k =>
        simp only [List.getElem?_cons_succ] at hi
        have := ih (b + 1) hb.2 k i hi
        rwa [show b + 1 + k = b + (k + 1) by omega] at this
  intro k i hi
  have := key code 0 h k i hi
  rwa [Nat.zero_add] at this

/-- The absolute value as compilers write it without a branch. -/
def absw (x : Word) : Word := (x ^^^ x.sshiftRight 31) - x.sshiftRight 31
run_cmd Lean.logInfo s!"CLOCK 4 {← IO.monoMsNow}"
theorem absw_pos {x : Word} (h : x.msb = false) : absw x = x := by rw [absw, asr_pos h, BitVec.xor_zero, BitVec.sub_zero]
run_cmd Lean.logInfo s!"CLOCK 5 {← IO.monoMsNow}"
theorem absw_neg {x : Word} (h : x.msb = true) : absw x = -x := by
  rw [absw, asr_neg h, show (4294967295#32 : Word) = BitVec.allOnes 32 by decide, BitVec.xor_allOnes, BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]
  rfl

run_cmd Lean.logInfo s!"CLOCK 6 {← IO.monoMsNow}"
/-- Quotient and remainder of absolute values, by the signs, in terms of the signed division. -/
theorem abs_div {x y : Word} {a b : Bool} (hx : x.msb = a) (hy : y.msb = b) :
    absw x / absw y = (bif a == b then x.sdiv y else -x.sdiv y) ∧ absw x % absw y = (bif a then -x.srem y else x.srem y) := by
  subst hx hy
  cases hx : x.msb <;> cases hy : y.msb <;>
    simp only [absw_pos, absw_neg, hx, hy, BitVec.sdiv, BitVec.srem, BitVec.neg_neg, BitVec.udiv_eq, BitVec.umod_eq, beq_self_eq_true, cond_true, cond_false, and_self] <;>
    exact ⟨by simp, by simp⟩

end CortexM.Prove
