import CC2Lean
open CC2Lean
namespace lop_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [s, d] => s.length == n.toNat && 1 ≤ n.toNat && d.length == n.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n], [s, d], [s', d'] => s' == s && d' == s.dropLast ++ d.drop (n.toNat - 1)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], [[1], [2]]⟩, by decide⟩
end lop_ok
