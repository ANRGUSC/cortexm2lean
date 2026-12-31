import CC2Lean
open CC2Lean
namespace flip_bytes
/-- Exclusive or of every byte with the same key, in place. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, _], [p] => p.length == n.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_, k], [p], [p'] => p' == p.map (· ^^^ k.setWidth 8)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3, 9], [[1, 2, 3]]⟩, by decide⟩
end flip_bytes
