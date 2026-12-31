import CC2Lean
open CC2Lean
namespace band_w_value
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, _], [p] => p.length == 100 && n.toNat ≤ 100
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, v], [p], [p'] => p' == ((List.replicate n.toNat (v.setWidth 8) ++ p.drop n.toNat).set 2 7).set 90 8
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3, 1], [List.replicate 100 0]⟩, by decide⟩
end band_w_value
