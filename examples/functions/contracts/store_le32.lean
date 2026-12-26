import CC2Lean
open CC2Lean
namespace store_le32
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [p] => p.length = 4
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [v], [p] => p == (List.range 4).map fun k => (v >>> (8 * k)).setWidth 8
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[[1,2,3,4]]⟩, by decide⟩
end store_le32
