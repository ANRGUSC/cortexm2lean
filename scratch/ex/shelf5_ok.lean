import CC2Lean
open CC2Lean
namespace shelf5_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, k], [] => n.toNat < 256 && k.toNat = 5
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, k], [] => o.ret.toNat == n.toNat / 5
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7, 5], []⟩, by decide⟩
end shelf5_ok
