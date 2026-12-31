import CortexM.Prove
/-! Facts without variables, as they stay behind when a word was replaced by one of its values. Checked by tests/test_prove.py. -/
open Lean Elab Tactic CortexM.Prove

elab "drop_closed" : tactic => do
  match ← dropClosed (← getMainGoal) with
  | some g => replaceMainGoal [g]
  | none => replaceMainGoal []

-- a false one ends the path
theorem masked (h : 3#32 &&& 6#32 = 0#32) : False := by drop_closed
theorem negated (h : ¬ 2 ≤ 5) (P : Prop) : P := by drop_closed
theorem plain (P : Prop) (h : False) : P := by drop_closed
-- a true one goes, and the goal stays
theorem kept (P : Prop) (hP : P) (h : 3#32 &&& 8#32 = 0#32) : P := by
  drop_closed
  fail_if_success have := h
  exact hP
#print axioms masked
#print axioms negated
