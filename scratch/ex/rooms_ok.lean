import CC2Lean
open CC2Lean
namespace rooms_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a, b, k], [] => a.toNat < 64 && b.toNat < 64 && k.toNat = 9
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a, b, k], [] => o.ret.toNat == a.toNat / 9 + b.toNat / 9
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7, 7, 9], []⟩, by decide⟩
end rooms_ok
