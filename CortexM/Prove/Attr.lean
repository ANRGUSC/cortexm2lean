import Lean
/-- Rewrites for values of registers and memory during symbolic execution. -/
register_simp_attr cm_val
/-- Rewrites for contracts: byte lists, numbers. -/
register_simp_attr cm_post

/-- The environment at the start of a proof. Evaluation in the current one would wait until the kernel has checked all theorems so far. -/
initialize startEnv : IO.Ref (Option Lean.Environment) ← IO.mkRef none

/-- Weak head normal form of a closed term by the kernel's evaluator. What comes out is a guess that the final proof has to confirm. -/
def quickWhnf (e : Lean.Expr) : Lean.CoreM (Except Lean.Kernel.Exception Lean.Expr) := do
  if let some env ← startEnv.get then
    if let .ok r := Lean.Kernel.whnf env {} e then return .ok r
  return Lean.Kernel.whnf (← Lean.getEnv) {} e
