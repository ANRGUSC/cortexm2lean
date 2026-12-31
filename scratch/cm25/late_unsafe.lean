import CC2Lean
open CC2Lean
namespace late_unsafe
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [s] => 3 ≤ s.length && s.idxOf 0 < s.length
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [s], [s'] => s' == s
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[1, 1, 0]]⟩, by decide⟩
end late_unsafe
