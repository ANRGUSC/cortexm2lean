import CortexM.Prove
/- Generic statements about the low bits of a bounded word, and what the prover's own preprocessing makes of them. -/
open Lean Meta Elab Tactic CortexM.Prove
set_option linter.unusedVariables false
elab "pre" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let (c, procs) ← natSimp
    for d in ← getLCtx do
      if d.isImplementationDetail || !(← isProp d.type) then continue
      let (r, _) ← simp d.type c procs
      logInfo m!"{d.userName}: {r.expr}"
    let (r, _) ← simp (← instantiateMVars (← g.getType)) c procs
    logInfo m!"goal: {r.expr}"
    let mut fs := []
    for d in ← getLCtx do
      if d.isImplementationDetail || !(← isProp d.type) then continue
      let (r, _) ← simp d.type c procs
      fs := (← match r.proof? with | some p => mkEqMP p d.toExpr | none => pure (mkExpectedPropHint d.toExpr r.expr)) :: fs
    for beats in [4000, 20000, 200000] do
      let t0 ← IO.monoMsNow
      let m ← omegaProve.core fs (← g.getType) beats
      logInfo m!"core with {beats}: {m.isSome}, {(← IO.monoMsNow) - t0} ms"
    g.admit
example (n m : BitVec 32) (h1 : m.toNat ≤ 64) (h2 : n.toNat ≤ m.toNat) (h3 : (BitVec.setWidth 8 n).toNat ≤ 31) :
    (BitVec.setWidth 8 (BitVec.setWidth 5 n)).toNat = (BitVec.setWidth 8 n).toNat := by pre
example (n m : BitVec 32) (h1 : m.toNat ≤ 64) (h2 : n.toNat ≤ m.toNat) (h3 : (BitVec.setWidth 8 n).toNat ≤ 31) (h0 : 1 ≤ n.toNat)
    (a : n - (n + 4294967295#32) = 1#32)
    (b : BitVec.setWidth 32 (BitVec.setWidth 8 n) - (BitVec.setWidth 32 (BitVec.setWidth 8 n) + 4294967295#32) = 1#32)
    (c : BitVec.setWidth 32 (BitVec.setWidth 5 n) - BitVec.setWidth 32 (BitVec.setWidth 5 n) + 1#32 = 1#32) :
    (BitVec.setWidth 8 (BitVec.setWidth 5 n)).toNat = (BitVec.setWidth 8 n).toNat := by pre
