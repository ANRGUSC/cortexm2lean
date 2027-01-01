import CC2Lean
open CC2Lean
namespace usage_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [m, h], [] => m.toNat < 2^32 && h.toNat < 2^32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [m, h], [] => o.ret.toNat == m.toNat / h.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7, 2], []⟩, by decide⟩
end usage_ok
