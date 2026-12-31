import CC2Lean
open CC2Lean
namespace eats_itself_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [p] => p.idxOf 7 < p.length
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [p], [p'] => p' == List.replicate (p.idxOf 7) 7 ++ p.drop (p.idxOf 7)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[1, 7]]⟩, by decide⟩
end eats_itself_bad
