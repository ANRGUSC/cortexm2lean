import CC2Lean
open CC2Lean
namespace fill_groups
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, _], [p] => p.length == 12 && 1 ≤ n.toNat && n.toNat ≤ 12
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, c], [p], [q] => q == List.replicate n.toNat (c.setWidth 8) ++ p.drop n.toNat
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 7], [[0,0,0,0,0,0,0,0,0,0,0,0]]⟩, by decide⟩
end fill_groups
