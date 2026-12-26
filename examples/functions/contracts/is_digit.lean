import CC2Lean
open CC2Lean
namespace is_digit
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [c], [] => o.ret == if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then 1 else 0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end is_digit
