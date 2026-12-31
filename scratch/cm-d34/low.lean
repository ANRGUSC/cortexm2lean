import CortexM.Prove
/- Generic statements about the low bits of a bounded word, and what the prover's own preprocessing makes of them. -/
open Lean Meta Elab Tactic CortexM.Prove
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
    let r ← tryCatchRuntimeEx (do let m ← omegaProve.core ((← getLCtx).foldl (init := []) fun l d => if d.isImplementationDetail then l else d.toExpr :: l) (← g.getType); return s!"core: {m.isSome}") fun e => return s!"core: error {← e.toMessageData.toString}"
    logInfo m!"{r}"
    g.admit
example (n m : BitVec 32) (h1 : m.toNat ≤ 64) (h2 : n.toNat ≤ m.toNat) (h3 : (BitVec.setWidth 8 n).toNat ≤ 31) :
    (BitVec.setWidth 8 (BitVec.setWidth 5 n)).toNat = (BitVec.setWidth 8 n).toNat := by pre
example (n m : BitVec 32) (h1 : m.toNat ≤ 64) (h2 : n.toNat ≤ m.toNat) (h3 : (BitVec.setWidth 8 n).toNat ≤ 31) (h0 : 1 ≤ n.toNat)
    (a : n - (n + 4294967295#32) = 1#32)
    (b : BitVec.setWidth 32 (BitVec.setWidth 8 n) - (BitVec.setWidth 32 (BitVec.setWidth 8 n) + 4294967295#32) = 1#32)
    (c : BitVec.setWidth 32 (BitVec.setWidth 5 n) - BitVec.setWidth 32 (BitVec.setWidth 5 n) + 1#32 = 1#32) :
    (BitVec.setWidth 8 (BitVec.setWidth 5 n)).toNat = (BitVec.setWidth 8 n).toNat := by pre
