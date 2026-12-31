import CC2Lean
open CC2Lean
namespace copy_bytes
/-- The target may be longer than what is copied. Its rest stays. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [to, source] => source.length == n.toNat && n.toNat ≤ to.length
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_], [to, source], [to', source'] => to' == splice to 0 source && source' == source
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [[1, 2, 3], [4, 5]]⟩, by decide⟩
end copy_bytes
