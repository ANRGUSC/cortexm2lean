import Lean.Environment
import Lean.Replay
/-!
Judges compiled theorems of the proof tool, in a process of its own:

`checkproof prove|refute SYSROOT_LIB PROJECT_LIB OUT IMAGE_MODULE CONTRACT_MODULE CONTRACT THEOREM_MODULE THEOREM [THEOREM_MODULE THEOREM ...]`

A contract is a Lean file, and a Lean file can change what later text means. So nothing that the contract file defines for
the parser or the elaborator is loaded here: modules are read as plain constants, no initialiser runs, no notation, macro
or option takes part. Then

1. only this project's modules, Lean's own ones and the modules named above may be loaded,
2. Lean's kernel checks every constant of the named modules again, on top of the library alone,
3. the type of each theorem must be, as an expression, one of the claims about the image and the signature of
   IMAGE_MODULE and the contract of CONTRACT_MODULE, or such a claim behind hypotheses,
4. the axioms are collected here, and only the three standard ones pass,
5. the label is decided here, by `label`, from the attempt (`prove` or `refute`) and all theorems of the call together. It
   belongs to the first theorem. The others are its witness and what it was derived from.

Prints one line for each theorem: the claim, whether the image has writable data, the label (`-` after the first line),
why the label is not a stronger one, and the axioms. No field is ever empty. Exit code 1 and a reason otherwise.

`start-data` (scorecard v1.1) is the label of exactly one statement: `MeetsContractStartData image startData signature contract`,
where `startData` is the list that the importer wrote into IMAGE_MODULE (every writable section of the ELF, whole; a second
reader compares it with the ELF before any proof). That is the claim for any data with one more premise. The same claim with
another list, or one of the claims behind hypotheses, is judged too, is `conditional`, and its line says why it is not in the class. A type of any
other shape is refused, also one that has its premise inside the unfolded statement.
-/
open Lean

/-- What the type of a theorem is. -/
inductive Claim where
  /-- `MeetsContract image signature contract` -/
  | meets
  /-- `MeetsContractAnyData image signature contract` -/
  | meetsAny
  /-- `MeetsContractStartData image startData signature contract`, with the generated list -/
  | meetsStart
  /-- `MeetsContractStartData image d signature contract` with any other list -/
  | meetsOther
  /-- one of the four above behind hypotheses -/
  | meetsExtra
  /-- `¬ MeetsContract image signature contract` -/
  | fails
  /-- `Callable image signature contract` -/
  | callable
  /-- `CallableStartData image startData signature contract`, with the generated list -/
  | callableStart
  deriving DecidableEq

/-- What the caller tried: to prove the contract, or to refute it. -/
inductive Attempt where
  | prove | refute
  deriving DecidableEq

inductive Label where
  | unconditional | startData | conditional | contradicted
  /-- the theorems hold, but together they give no label for this attempt -/
  | refused
  deriving DecidableEq

/-- Why a label is not a stronger one. -/
inductive Why where
  | none | reached | otherList | hypotheses | noWitness | noLabel
  deriving DecidableEq

/-- The label of the first of the claims that were judged in one call. `data` says whether the image has writable data that
the function reaches.

A proof counts only beside a witness that some allowed input fits into memory, else it might be about nothing; for
`start-data` that input has to fit beside all start data. A refutation counts only where the caller tried to refute, and a proof only
where it tried to prove: a contract file can make either attempt prove something else. -/
def label (a : Attempt) (data : Bool) : List Claim → Label × Why
  | [] => (.refused, .noLabel)
  | c :: rest =>
    match a, c, rest.contains .callable, rest.contains .callableStart with
    | .prove, .meetsAny, true, _ => (.unconditional, .none)
    | .prove, .meets, true, _ => if data then (.conditional, .reached) else (.unconditional, .none)
    | .prove, .meetsStart, _, true => (.startData, .none)
    | .prove, .meetsStart, true, false => (.conditional, .noWitness)
    | .prove, .meetsOther, true, _ | .prove, .meetsOther, _, true => (.conditional, .otherList)
    | .prove, .meetsExtra, true, _ | .prove, .meetsExtra, _, true => (.conditional, .hypotheses)
    | .refute, .fails, _, _ => if rest.isEmpty then (.contradicted, .none) else (.refused, .noLabel)
    | _, _, _, _ => (.refused, .noLabel)

/-- `start-data` is the label of the one statement with the generated list, in an attempt to prove, beside its own witness, and of nothing else. -/
theorem label_startData (a : Attempt) (d : Bool) (c : Claim) (rest : List Claim) :
    (label a d (c :: rest)).1 = .startData ↔ a = .prove ∧ c = .meetsStart ∧ rest.contains .callableStart = true := by
  cases a <;> cases c <;> cases d <;> cases h1 : rest.contains .callable <;> cases h2 : rest.contains .callableStart <;>
    cases h3 : rest.isEmpty <;> simp_all [label]

/-- Only the two older claims are `unconditional`, in an attempt to prove, beside a witness, and `MeetsContract` only without writable data. -/
theorem label_unconditional (a : Attempt) (d : Bool) (c : Claim) (rest : List Claim) :
    (label a d (c :: rest)).1 = .unconditional ↔
      a = .prove ∧ (c = .meetsAny ∨ c = .meets ∧ d = false) ∧ rest.contains .callable = true := by
  cases a <;> cases c <;> cases d <;> cases h1 : rest.contains .callable <;> cases h2 : rest.contains .callableStart <;>
    cases h3 : rest.isEmpty <;> simp_all [label]

/-- What `tools/prove/core.py` answered before this function existed (commit 1b2fcbc, the end of `decide`), for the theorems it judged: two in an
attempt to prove, one in an attempt to refute. Every other list was refused. -/
def labelBefore (a : Attempt) (data : Bool) (claims : List Claim) : Label :=
  match a, claims with
  | .prove, [c, w] =>
    if w = .callable ∧ (c = .meets ∨ c = .meetsAny) then
      if c = .meets ∧ data = true then .conditional else .unconditional
    else .refused
  | .refute, [c] => if c = .fails then .contradicted else .refused
  | _, _ => .refused

/-- The claims that existed before. -/
def Claim.old : Claim → Bool
  | .meets | .meetsAny | .fails | .callable => true
  | _ => false

/-- For the calls that the tool made before, about the claims that existed then, no answer has changed. -/
theorem label_before_prove (d : Bool) (c w : Claim) (hc : c.old = true) (hw : w.old = true) :
    (label .prove d [c, w]).1 = labelBefore .prove d [c, w] := by
  cases d <;> cases c <;> cases w <;> first | rfl | (simp [Claim.old] at hc) | (simp [Claim.old] at hw)
theorem label_before_refute (d : Bool) (c : Claim) (hc : c.old = true) :
    (label .refute d [c]).1 = labelBefore .refute d [c] := by
  cases d <;> cases c <;> first | rfl | (simp [Claim.old] at hc)

def Claim.text : Claim → String
  | .meets => "meets" | .meetsAny => "meets any data" | .meetsStart => "meets start data"
  | .meetsOther => "meets other data" | .meetsExtra => "meets under hypotheses" | .fails => "fails"
  | .callable => "callable" | .callableStart => "callable start data"

def Label.text : Label → String
  | .unconditional => "unconditional" | .startData => "start-data" | .conditional => "conditional"
  | .contradicted => "contradicted" | .refused => "refused"

def Why.text : Why → String
  | .none => "-"
  | .reached => "premise: start values of the ranges that this function reaches, not of every writable section"
  | .otherList => "premise: a list that is not the generated start data"
  | .hypotheses => "premise: hypotheses in front of the claim"
  | .noWitness => "no input is shown to fit beside the start data"
  | .noLabel => "these theorems give no label for this attempt"

def Attempt.of? : String → Option Attempt
  | "prove" => some .prove | "refute" => some .refute | _ => none

def standard : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- A list written out: `List.cons` and `List.nil` only at the top. -/
partial def isListLit (e : Expr) : Bool :=
  e.isAppOfArity ``List.nil 1 || (e.isAppOfArity ``List.cons 3 && isListLit e.appArg!)

/-- What stands behind all hypotheses. -/
def conclusion : Expr → Expr
  | .forallE _ _ b _ => conclusion b
  | e => e

/-- Every axiom that `c` depends on. -/
partial def axiomsOf (env : Kernel.Environment) (c : Name) : IO (List Name) := do
  let mut seen : NameHashSet := {}
  let mut todo := #[c]
  let mut out := []
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| .userError s!"unknown constant {n}"
    if ci matches .axiomInfo _ then out := n :: out
    for m in ci.getUsedConstantsAsSet do
      unless seen.contains m do todo := todo.push m
    if let .inductInfo i := ci then todo := todo ++ i.ctors
  return out

def judge (args : List String) : IO Unit := do
  let att :: sys :: lib :: out :: im :: cm :: con :: thms := args | throw <| .userError "usage: see CheckMain.lean"
  let some att := Attempt.of? att | throw <| .userError "usage: see CheckMain.lean"
  let rec pairs : List String → IO (List (Name × Name))
    | m :: t :: r => return (m.toName, t.toName) :: (← pairs r)
    | [] => return []
    | _ => throw <| .userError "a theorem needs its module and its name"
  let thms ← pairs thms
  let (im, cm, con) := (im.toName, cm.toName, con.toName)
  searchPathRef.set [sys, lib, out]
  let base ← importModules #[{ module := `CortexM.Prove }, { module := `CC2Lean }] {}
  let all ← importModules (#[{ module := `CortexM.Prove }, { module := im }, { module := cm }] ++ thms.toArray.map fun t => { module := t.1 }) {}
  let known : NameHashSet := base.header.moduleNames.foldl (·.insert ·) {}
  let own := im :: cm :: thms.map (·.1)
  let mut new : Std.HashMap Name ConstantInfo := {}
  let mut from_ : NameMap Name := {}
  for m in all.header.moduleNames, d in all.header.moduleData do
    if known.contains m then continue
    unless own.contains m do throw <| .userError s!"module {m} doesn't belong here"
    for c in d.constants do
      new := new.insert c.name c
      from_ := from_.insert c.name m
  let env ← base.toKernelEnv.replay new
  let image := im ++ `image; let signature := im ++ `signature
  for (c, m) in [(image, im), (signature, im), (con, cm)] do
    unless from_.find? c == some m do throw <| .userError s!"{c} isn't from {m}"
  let some (.defnInfo v) := env.find? image | throw <| .userError "no image"
  unless v.value.isAppOfArity `CortexM.Machine.Image.mk 5 do throw <| .userError "the image is not a literal"
  let data := !v.value.appArg!.isAppOf ``List.nil
  -- the generated list of the image module, if it has one
  let start := im ++ `startData
  let fixed := match env.find? start with
    | some (.defnInfo d) => from_.find? start == some im && isListLit d.value
    | _ => false
  let claim (f : Name) := mkApp3 (mkConst f) (mkConst image) (mkConst signature) (mkConst con)
  let (meets, any) := (claim `CortexM.Machine.MeetsContract, claim `CortexM.Machine.MeetsContractAnyData)
  -- the list of a claim that has one, if the rest of it is about this image, signature and contract
  let listOf (f : Name) (e : Expr) : Option Expr :=
    if e.isAppOfArity f 4 && e.getArg! 0 == mkConst image && e.getArg! 2 == mkConst signature && e.getArg! 3 == mkConst con
    then some (e.getArg! 1) else none
  let generated (l : Expr) := fixed && l == mkConst start
  let classify (t : Expr) : Option Claim :=
    if t == meets then some .meets
    else if t == any then some .meetsAny
    else if t == mkNot meets then some .fails
    else if t == claim `CortexM.Machine.Callable then some .callable
    else if let some l := listOf `CortexM.Machine.MeetsContractStartData t then some (if generated l then .meetsStart else .meetsOther)
    else if let some l := listOf `CortexM.Machine.CallableStartData t then (if generated l then some .callableStart else none)
    else
      let b := conclusion t
      if t.isForall && !b.hasLooseBVars && (b == meets || b == any || (listOf `CortexM.Machine.MeetsContractStartData b).isSome)
      then some .meetsExtra else none
  let mut found := #[]
  for (m, t) in thms do
    unless from_.find? t == some m do throw <| .userError s!"{t} isn't from {m}"
    let some (.thmInfo ti) := env.find? t | throw <| .userError s!"{t} is no theorem"
    let some what := (if ti.levelParams.isEmpty then classify ti.type else none) | throw <| .userError s!"{t} claims something else"
    let ax ← axiomsOf env t
    if let some a := ax.find? (!standard.contains ·) then throw <| .userError s!"{t} uses the axiom {a}"
    found := found.push (what, ax)
  let (lab, why) := label att data (found.toList.map (·.1))
  for ((what, ax), k) in found.zipIdx do
    let (lab, why) := if k == 0 then (lab.text, why.text) else ("-", "-")
    let ax := if ax.isEmpty then "none" else ", ".intercalate (ax.map toString).mergeSort
    IO.println s!"{what.text}; {if data then "data" else "no data"}; {lab}; {why}; {ax}"

def main (args : List String) : IO UInt32 := do
  try judge args; return 0
  catch e => IO.println s!"refused: {e}"; return 1
