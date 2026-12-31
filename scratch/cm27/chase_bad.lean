import CC2Lean
open CC2Lean
namespace chase_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [[c], [e]] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [[c], [e]], [[c1], [e1]] => c1 == e1 && e1 == e
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[5], [5]]⟩, by decide⟩
end chase_bad
