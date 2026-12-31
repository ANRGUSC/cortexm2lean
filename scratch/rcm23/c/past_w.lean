import CC2Lean
open CC2Lean
namespace past_w
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, _], [] => n.toNat ≤ 97
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, v], [] => v.toNat == v.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3, 1], []⟩, by decide⟩
end past_w
