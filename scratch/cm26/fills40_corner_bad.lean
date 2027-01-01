import CC2Lean
open CC2Lean
namespace fills40_corner_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, m, v], [a, b] => a.length == n.toNat && b.length == m.toNat && decide (n.toNat ≤ 40) && decide (m.toNat ≤ 40)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, m, v], [a, b], [a', b'] => a' == List.replicate n.toNat (v.setWidth 8) && b' == List.replicate m.toNat (~~~ (v.setWidth 8)) && !(n.toNat == 40 && m.toNat == 40)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1, 2], [[0], [0]]⟩, by decide⟩
end fills40_corner_bad
