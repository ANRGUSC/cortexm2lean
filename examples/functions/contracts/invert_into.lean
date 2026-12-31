import CC2Lean
open CC2Lean
namespace invert_into
/-- Buffers of any length, both of `n` bytes. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [a, b] => a.length == n.toNat && b.length == n.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [a, _], [a', b'] => a' == a && b' == a.map (~~~ ·)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [[1, 2], [4, 5]]⟩, by decide⟩
end invert_into
