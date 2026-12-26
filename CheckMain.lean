import Lean.Environment
import Lean.Replay
/-!
Judges compiled theorems of the proof tool, in a process of its own:

`checkproof SYSROOT_LIB PROJECT_LIB OUT IMAGE_MODULE CONTRACT_MODULE CONTRACT THEOREM_MODULE THEOREM [THEOREM_MODULE THEOREM ...]`

A contract is a Lean file, and a Lean file can change what later text means. So nothing that the contract file defines for
the parser or the elaborator is loaded here: modules are read as plain constants, no initialiser runs, no notation, macro
or option takes part. Then

1. only this project's modules, Lean's own ones and the modules named above may be loaded,
2. Lean's kernel checks every constant of the named modules again, on top of the library alone,
3. the type of each theorem must be, as an expression, one of the four claims about the image and the signature of
   IMAGE_MODULE and the contract of CONTRACT_MODULE,
4. the axioms are collected here, and only the three standard ones pass.

Prints one line for each theorem: the claim, whether the image has writable data, and the axioms. Exit code 1 and a reason otherwise.
-/
open Lean

def standard : List Name := [`propext, `Classical.choice, `Quot.sound]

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
  let sys :: lib :: out :: im :: cm :: con :: thms := args | throw <| .userError "usage: see CheckMain.lean"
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
  let claim (f : Name) := mkApp3 (mkConst f) (mkConst image) (mkConst signature) (mkConst con)
  let claims := [("meets", claim `CortexM.Machine.MeetsContract), ("meets any data", claim `CortexM.Machine.MeetsContractAnyData),
    ("fails", mkNot (claim `CortexM.Machine.MeetsContract)), ("callable", claim `CortexM.Machine.Callable)]
  for (m, t) in thms do
    unless from_.find? t == some m do throw <| .userError s!"{t} isn't from {m}"
    let some (.thmInfo ti) := env.find? t | throw <| .userError s!"{t} is no theorem"
    let some (what, _) := claims.find? fun c => ti.levelParams.isEmpty && ti.type == c.2 | throw <| .userError s!"{t} claims something else"
    let ax ← axiomsOf env t
    if let some a := ax.find? (!standard.contains ·) then throw <| .userError s!"{t} uses the axiom {a}"
    IO.println s!"{what}; {if data then "data" else "no data"}; {", ".intercalate (ax.map toString).mergeSort}"

def main (args : List String) : IO UInt32 := do
  try judge args; return 0
  catch e => IO.println s!"refused: {e}"; return 1
