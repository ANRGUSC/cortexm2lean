import CC2Lean
open CC2Lean
namespace join_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, m, k], [a, b] => a.length == n.toNat && b.length == m.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, m, k], [a, b], [a', b'] => a' == a && b' == b && o.ret.toNat == ((a.dropLast ++ b).getD k.toNat 0).toNat
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1, 1], [[1], [1]]⟩, by decide⟩
end join_bad
