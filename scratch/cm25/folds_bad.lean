import CC2Lean
open CC2Lean
namespace folds_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [s] => s.length == 12
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [s], [s'] => s' == s && o.ret.toNat == 0
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [List.replicate 12 0]⟩, by decide⟩
end folds_bad
