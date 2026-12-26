import CortexM.Machine.Entry
import CortexM.Machine.Lemmas
import Lean
/-! A contract that the compiled code does not meet: one input with its whole run is the proof. -/
namespace CortexM.Prove
open CortexM.Machine CC2Lean

/-- The entry state of the counterexamples: everything that the call convention leaves open is 0. -/
def plainEntry (img : Image) (g : Signature) (i : In) (l : Layout) : State :=
  entryState img g i l (fun _ => 0) {} (fun _ => 0)

/-- The function returns, and `post` is false. -/
def badRun (img : Image) (g : Signature) (c : Contract) (i : In) (l : Layout) (n : Nat) : Bool :=
  match run (callConfig img g i l) l.ret n (plainEntry img g i l) with
  | .done s => !c.post i (outcome g i l s)
  | _ => false

theorem refute {img : Image} {g : Signature} {c : Contract} (i : In) (l : Layout) (n : Nat) (hp : c.pre i = true) (hf : Fits img g i l)
    (hb : badRun img g c i l n = true) : ¬ MeetsContract img g c := by
  intro h
  obtain ⟨m, s, hr, he⟩ := h i l (plainEntry img g i l) hp hf (entryState_entry hf ..)
  simp only [badRun] at hb
  split at hb
  · rename_i t ht
    have h1 := run_mono hr n
    have h2 := run_mono ht m
    rw [Nat.add_comm n m, h1] at h2
    injection h2 with h2
    subst h2
    rw [he.post] at hb; cases hb
  · cases hb

def ofNat64 (n : Nat) : BitVec 64 := BitVec.ofNat 64 n
def zeros (n : Nat) : List Byte := List.replicate n 0

/-- Addresses for the regions of an input, far from the image. -/
def plainLayout (g : Signature) (i : In) : Layout where
  addrs := (i.regions.foldl (fun (a : List Word × Nat) r => (a.1 ++ [BitVec.ofNat 32 a.2], a.2 + (r.length + 23) / 16 * 16)) ([], 0x40000000)).1
  sp := BitVec.ofNat 32 (0x50000000 + (g.stack + 7) / 8 * 8)
  ret := 0x60000000#32

/-- Inputs at the edges of the types, few enough to run all. -/
def edges : List Param → List In
  | [] => [⟨[], []⟩]
  | .int n _ :: ps =>
    let top := 2 ^ (8 * n)
    (edges ps).flatMap fun i => [0, 1, 2, top / 2 - 1, top / 2, top - 1].map fun v => ⟨BitVec.ofNat 64 v :: i.scalars, i.regions⟩
  | .region _ :: ps =>
    (edges ps).flatMap fun i => [0, 1, 2, 4, 8, 12, 16, 20, 24, 32].map fun n => ⟨i.scalars, List.replicate n 0 :: i.regions⟩

/-- The first edge input that the contract intends and the code gets wrong, with the number of steps. -/
def findBad (img : Image) (g : Signature) (c : Contract) (steps : Nat) : Option (List Nat × List Nat) :=
  ((edges g.params).filter c.pre).findSome? fun i =>
    if badRun img g c i (plainLayout g i) steps then some (i.scalars.map (·.toNat), i.regions.map (·.length)) else none

open Lean Meta Elab Tactic
unsafe def evalFind (e : Expr) : MetaM (Option (List Nat × List Nat)) := do evalExpr _ (← inferType e) e
@[implemented_by evalFind] opaque evalFindI (e : Expr) : MetaM (Option (List Nat × List Nat))

/-- Proof of `¬ MeetsContract ..` by an input at the edge of the types, if there is one. -/
elab "refute_contract" : tactic => do
  let g ← getMainGoal
  let_expr Not p := ← instantiateMVars (← g.getType) | throwError "not a refutation"
  let_expr MeetsContract img sig c := p | throwError "not a MeetsContract goal"
  let some (vs, rs) ← evalFindI (← mkAppM ``findBad #[img, sig, c, mkNatLit 2000]) | throwError "no counterexample at the edges of the types"
  let vsS := Syntax.mkApp (mkIdent ``List.map) #[mkIdent ``ofNat64, quote vs]
  let rsS := Syntax.mkApp (mkIdent ``List.map) #[mkIdent ``zeros, quote rs]
  let sg ← Term.exprToSyntax sig
  evalTactic (← `(tactic| exact refute (⟨$vsS, $rsS⟩ : In) (plainLayout $sg ⟨$vsS, $rsS⟩) 2000 (by decide +kernel) (by decide +kernel) (by decide +kernel)))
end CortexM.Prove
