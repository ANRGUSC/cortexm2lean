import CortexM.Proofs

namespace CortexM

/-- Total register-body contract, including existence of successful execution.
    This is a contract over the finite word-sequence model, not firmware-level
    termination or a calling-convention guarantee. -/
def Ensures (code : List Halfword) (pre post : State → Prop) : Prop :=
  ∀ s, pre s → ∃ t, runWords code s = some t ∧ post t

theorem Ensures.empty (p : State → Prop) : Ensures [] p p := by
  intro s hs
  exact ⟨s, rfl, hs⟩

/-- A body contract composes with another contract whose precondition is the
    established postcondition. No "verified" result for a rejected prefix. -/
theorem Ensures.sequence {a b : List Halfword} {p q r : State → Prop}
    (ha : Ensures a p q) (hb : Ensures b q r) : Ensures (a ++ b) p r := by
  intro s hs
  obtain ⟨m, hm, hq⟩ := ha s hs
  obtain ⟨t, ht, hr⟩ := hb m hq
  exact ⟨t, by simp [runWords_append, hm, ht], hr⟩

theorem Ensures.consequence {code : List Halfword} {p p' q q' : State → Prop}
    (h : Ensures code p q) (entry : ∀ s, p' s → p s)
    (exit : ∀ s, q s → q' s) : Ensures code p' q' := by
  intro s hs
  obtain ⟨t, ht, hq⟩ := h s (entry s hs)
  exact ⟨t, ht, exit t hq⟩

/-- When two separately proved bodies refine the same mathematical contract,
    their observed results agree. Each architecture's concrete execution and
    correspondence still needs its own proof. -/
theorem agree_via_spec {A B X Y : Type} (f : X → Y)
    (left : X → Option A) (right : X → Option B)
    (obsA : A → Y) (obsB : B → Y)
    (hA : ∀ x, (left x).map obsA = some (f x))
    (hB : ∀ x, (right x).map obsB = some (f x)) :
    ∀ x, (left x).map obsA = (right x).map obsB := by
  intro x
  rw [hA x, hB x]

end CortexM
