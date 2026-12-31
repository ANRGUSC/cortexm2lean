import CC2Lean
open CC2Lean
namespace regrow_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [m, n], [a, b] => a.length == m.toNat && b.length == n.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_, _], [_, b], [_, b'] => b'.length == b.length
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], [[1], [2]]⟩, by decide⟩
end regrow_bad
