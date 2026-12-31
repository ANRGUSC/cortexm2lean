import CC2Lean
open CC2Lean
namespace both_noend
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [a, b] => a.length ≤ 100000 && b.length ≤ 100000 && a.idxOf 0 < a.length
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [a, b], [a', b'] => a' == a && b' == b
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[1, 0], [0, 1]]⟩, by decide⟩
end both_noend
