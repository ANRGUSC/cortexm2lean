import CC2Lean
open CC2Lean
namespace until_zero_short
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [a, b] => a.idxOf 0 < a.length && a.idxOf 0 ≤ b.length + 1
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [a, _], [a', _] => a' == a
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[0], [2]]⟩, by decide⟩
end until_zero_short
