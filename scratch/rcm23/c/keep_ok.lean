import CC2Lean
open CC2Lean
namespace keep_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, _], [] => n.toNat ≤ 96
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, v], [] => v.toNat == v.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3, 1], []⟩, by decide⟩
end keep_ok
