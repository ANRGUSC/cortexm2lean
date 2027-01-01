import CortexM.Prove
open CortexM.Prove Lean Meta Elab Tactic
elab "show_nat" : tactic => withMainContext do
  let (c, procs) ← natSimp
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isProp d.type then
      let (r, _) ← simp d.type c procs
      logInfo m!"{d.userName} : {d.type} becomes {r.expr}"
  let (r, _) ← simp (← getMainTarget) c procs
  logInfo m!"goal becomes {r.expr}"
example (x0 x1 x2 : BitVec 32) (h1 : 0 < x1.toNat) (h : x0 % x1 ≤ x2) (h' : ¬ x0 % x1 ≤ x2) (h2 : x0 / x1 ≤ x2) : x0.toNat % x1.toNat ≤ x2.toNat := by
  show_nat
  sorry
