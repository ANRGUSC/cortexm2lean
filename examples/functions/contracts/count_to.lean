import CC2Lean
open CC2Lean
namespace count_to
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [stop, value], [t, done] => t == [0] && done == [0, 0, 0, 0] && 0 < stop.toNat && 0 < value.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [stop, value], [t, done] => o.ret == value && t == [stop.setWidth 8] && done == bytes 4 value.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3, 9], [[0], [0, 0, 0, 0]]⟩, by decide⟩
end count_to
