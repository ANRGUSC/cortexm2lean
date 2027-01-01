import CC2Lean
open CC2Lean
namespace lay_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, m], [a, b] => a.length == n.toNat && b.length == m.toNat && decide (n.toNat ≤ 24) && decide (m.toNat ≤ 24)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, m], [a, b], [a', b'] => a' == List.replicate n.toNat 3 && b' == List.replicate m.toNat 3
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], [[0], [0]]⟩, by decide⟩
end lay_bad
