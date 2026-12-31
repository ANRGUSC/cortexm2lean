import CC2Lean
open CC2Lean
namespace push_up_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, d], [b] => b.length == n.toNat + d.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, d], [b], [b'] => b' == b.take d.toNat ++ b.take n.toNat
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], [[1, 2]]⟩, by decide⟩
end push_up_bad
