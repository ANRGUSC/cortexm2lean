import CC2Lean
open CC2Lean
namespace organ_puffs
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [p], [] => o.ret.toNat == if p.toNat < 70 then 3 * (p.toNat * p.toNat / 64 / 8 + 1) else 0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end organ_puffs
