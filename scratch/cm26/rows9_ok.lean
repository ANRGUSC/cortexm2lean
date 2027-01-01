import CC2Lean
open CC2Lean
namespace rows9_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, m, v], [a, b] => a.length == 4 * n.toNat && b.length == 4 * m.toNat && decide (n.toNat ≤ 9) && decide (m.toNat ≤ 9)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, m, v], [a, b], [a', b'] => decide (a'.take 1 = if n.toNat = 0 then [] else [v.setWidth 8]) && b'.length == b.length
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1, 2], [[0,0,0,0], [0,0,0,0]]⟩, by decide⟩
end rows9_ok
