import CC2Lean
open CC2Lean
namespace fill_bytes
/-- Any length: `n` is the size of the buffer. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, _], [p] => p.length == n.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, v], [_], [p'] => p' == List.replicate n.toNat (v.setWidth 8)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3, 9], [[1, 2, 3]]⟩, by decide⟩
end fill_bytes
