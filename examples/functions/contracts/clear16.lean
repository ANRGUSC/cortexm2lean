import CC2Lean
open CC2Lean
namespace clear16
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [p] => p.length = 16
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [], [p] => p == List.replicate 16 0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[],[List.replicate 16 7]⟩, by decide⟩
end clear16
