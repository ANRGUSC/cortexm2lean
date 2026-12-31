import CC2Lean
open CC2Lean
namespace forty_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [p] => p.length == 41
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [v], [p], [p'] => p' == List.replicate 39 (v.setWidth 8) ++ p.drop 39
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], [List.replicate 41 0]⟩, by decide⟩
end forty_bad
