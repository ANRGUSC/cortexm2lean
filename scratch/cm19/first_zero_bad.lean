import CC2Lean
open CC2Lean
namespace first_zero_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [s] => s.idxOf 0 < s.length
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [s], [s'] => s' == s && (o.ret.toNat == s.idxOf 0 && s.idxOf 0 != 70001)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[1, 0]]⟩, by decide⟩
end first_zero_bad
