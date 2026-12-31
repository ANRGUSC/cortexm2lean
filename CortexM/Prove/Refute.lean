import CortexM.Machine.Entry
import CortexM.Machine.Lemmas
import CortexM.Machine.StartData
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
def ofBytes (l : List Nat) : List Byte := l.map (BitVec.ofNat 8)

/-- Addresses for the regions of an input, far from the image. -/
def plainLayout (g : Signature) (i : In) : Layout where
  addrs := (i.regions.foldl (fun (a : List Word × Nat) r => (a.1 ++ [BitVec.ofNat 32 a.2], a.2 + (r.length + 23) / 16 * 16)) ([], 0x40000000)).1
  sp := BitVec.ofNat 32 (0x50000000 + (g.stack + 7) / 8 * 8)
  ret := 0x60000000#32

/-- At most about 300 elements, spread over the list. -/
def thin {α} (l : List α) : List α :=
  let k := l.length / 300 + 1
  (l.zipIdx.filter fun x => x.2 % k == 0).map (·.1)

/-- Inputs at the edges of the types, few enough to run all. -/
def edges : List Param → List In
  | [] => [⟨[], []⟩]
  | .int n _ :: ps =>
    let top := 2 ^ (8 * n)
    (thin (edges ps)).flatMap fun i => [0, 1, 2, top / 2 - 1, top / 2, top - 1].map fun v => ⟨BitVec.ofNat 64 v :: i.scalars, i.regions⟩
  | .region _ :: ps =>
    (thin (edges ps)).flatMap fun i => [0, 1, 2, 4, 8, 12, 16, 20, 24, 32].map fun n => ⟨i.scalars, List.replicate n 0 :: i.regions⟩

/-- The first edge input that the contract intends and the code gets wrong. -/
def findBad (img : Image) (g : Signature) (c : Contract) (steps : Nat) : Option (List Nat × List (List Nat)) :=
  ((edges g.params).filter c.pre).findSome? fun i =>
    if badRun img g c i (plainLayout g i) steps then some (i.scalars.map (·.toNat), i.regions.map (·.map (·.toNat))) else none

open Lean Meta Elab Tactic
unsafe def evalFind (e : Expr) : MetaM (Option (List Nat × List (List Nat))) := do evalExpr _ (← inferType e) e
@[implemented_by evalFind] opaque evalFindI (e : Expr) : MetaM (Option (List Nat × List (List Nat)))

/-- `¬ MeetsContract ..` by the run on one input, which the kernel evaluates. -/
def refuteBy (vs : List Nat) (rs : List (List Nat)) (steps : Nat) : TacticM Unit := do
  let_expr Not p := ← instantiateMVars (← (← getMainGoal).getType) | throwError "not a refutation"
  let_expr MeetsContract _ sig _ := p | throwError "not a MeetsContract goal"
  let sg ← Term.exprToSyntax sig
  evalTactic (← `(tactic| exact refute (⟨List.map ofNat64 $(quote vs), List.map ofBytes $(quote rs)⟩ : In)
    (plainLayout $sg ⟨List.map ofNat64 $(quote vs), List.map ofBytes $(quote rs)⟩) $(quote steps) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

/-- Proof of `¬ MeetsContract ..` by an input at the edge of the types, if there is one. -/
elab "refute_contract" : tactic => do
  let_expr Not p := ← instantiateMVars (← (← getMainGoal).getType) | throwError "not a refutation"
  let_expr MeetsContract img sig c := p | throwError "not a MeetsContract goal"
  let some (vs, rs) ← evalFindI (← mkAppM ``findBad #[img, sig, c, mkNatLit 2000]) | throwError "no counterexample at the edges of the types"
  refuteBy vs rs 2000

/-- Lengths for the regions of a signature. -/
def shapes : List Param → List (List Nat)
  | [] => [[]]
  | .int .. :: ps => shapes ps
  | .region _ :: ps => (thin (shapes ps)).flatMap fun ls => [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 17, 20, 24, 32, 36, 40, 64].map (· :: ls)
/-- Small numbers and the lengths of the regions for the integers. -/
def smallArgs (ns : List Nat) : List Param → List (List Nat)
  | [] => [[]]
  | .region _ :: ps => smallArgs ns ps
  | .int n _ :: ps => (thin (smallArgs ns ps)).flatMap fun vs => (ns.filter (· < 2 ^ (8 * n))).map (· :: vs)

/-- The first input at the edges of the types, or of small numbers that match the lengths of the regions, that the contract intends and
that fits into memory. -/
def findIn (img : Image) (g : Signature) (c : Contract) : Option (List Nat × List (List Nat)) :=
  let ok (i : In) := if c.pre i && decide (Fits img g i (plainLayout g i)) then some (i.scalars.map (·.toNat), i.regions.map (·.map (·.toNat))) else none
  match (edges g.params).findSome? ok with
  | some x => some x
  | none => (shapes g.params).findSome? fun ls => (smallArgs ((ls ++ ls.map (· / 2) ++ [0, 1, 2, 3, 4, 8]).eraseDups) g.params).findSome? fun vs =>
      [0, 1, 255].findSome? fun b => ok ⟨vs.map (BitVec.ofNat 64), ls.map fun n => List.replicate n (BitVec.ofNat 8 b)⟩

/-- The image with `d` as its writable data. -/
def withData (img : Image) (d : List Chunk) : Image := { img with data := d }

/-- Proof of `Callable ..` by an input at the edge of the types, if there is one. For `CallableStartData ..` the same search
runs on the image that has all start data as its writable data, so the input fits beside all of it. -/
elab "callable_contract" : tactic => do
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  let (img, sig, c, start) ← match_expr ty with
    | Callable img sig c => pure (img, sig, c, false)
    | CallableStartData img d sig c => pure (← mkAppM ``withData #[img, d], sig, c, true)
    | _ => throwError "not a Callable goal"
  let some (vs, rs) ← evalFindI (← mkAppM ``findIn #[img, sig, c]) | throwError "no allowed input among those tried"
  let sg ← Term.exprToSyntax sig
  if start then
    evalTactic (← `(tactic| exact ⟨(⟨List.map ofNat64 $(quote vs), List.map ofBytes $(quote rs)⟩ : In),
      plainLayout $sg ⟨List.map ofNat64 $(quote vs), List.map ofBytes $(quote rs)⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩))
  else
    evalTactic (← `(tactic| exact ⟨(⟨List.map ofNat64 $(quote vs), List.map ofBytes $(quote rs)⟩ : In),
      plainLayout $sg ⟨List.map ofNat64 $(quote vs), List.map ofBytes $(quote rs)⟩, by decide +kernel, by decide +kernel⟩))

end CortexM.Prove
