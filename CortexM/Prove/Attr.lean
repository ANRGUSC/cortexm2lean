import Lean
import Std.Data.HashMap
/-- Rewrites for values of registers and memory during symbolic execution. -/
register_simp_attr cm_val
/-- Rewrites for contracts: byte lists, numbers. -/
register_simp_attr cm_post

/-- The environment at the start of a proof. Evaluation in the current one would wait until the kernel has checked all theorems so far. -/
initialize startEnv : IO.Ref (Option Lean.Environment) ← IO.mkRef none

/-- A large number that proofs contain, such as a truth table. Lean's own hash of a number takes only its lowest bits, which are the same
for many tables, so bits from the middle count, too. -/
structure TableKey where
  n : Nat
  deriving BEq
instance : Hashable TableKey := ⟨fun k => mixHash (hash k.n) (hash (k.n >>> (k.n.log2 / 2)))⟩

/-- One expression for each large number in the proofs so far, see `shareTables`. -/
initialize tableLits : IO.Ref (Std.HashMap TableKey Lean.Expr) ← IO.mkRef {}

/-- The same term, in which equal large numbers are one object, also those of earlier proofs. Lean writes each object to the compiled file
once, so tables that many goals need don't make the file and the memory for writing it larger. The kernel sees the same term as before. -/
def shareTables (e : Lean.Expr) : Lean.CoreM Lean.Expr :=
  Lean.Core.transform e (pre := fun e => do
    let .lit (.natVal n) := e | return .continue
    if n < 2 ^ 64 then return .done e
    return .done (← tableLits.modifyGet fun m => match m[(⟨n⟩ : TableKey)]? with
      | some e' => (e', m)
      | none => (e, m.insert ⟨n⟩ e)))

/-- Weak head normal form of a closed term by the kernel's evaluator. What comes out is a guess that the final proof has to confirm. -/
def quickWhnf (e : Lean.Expr) : Lean.CoreM (Except Lean.Kernel.Exception Lean.Expr) := do
  if let some env ← startEnv.get then
    if let .ok r := Lean.Kernel.whnf env {} e then return .ok r
  return Lean.Kernel.whnf (← Lean.getEnv) {} e
