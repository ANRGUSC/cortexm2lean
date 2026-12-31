import CC2Lean
open CC2Lean
namespace until_zero_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [a, b] => a.length == b.length && a.idxOf 0 < a.length
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [a, b], [_, b'] => b' == a.take (a.idxOf 0 + 1) ++ b.drop (a.idxOf 0 + 1)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[0], [2]]⟩, by decide⟩
end until_zero_bad
