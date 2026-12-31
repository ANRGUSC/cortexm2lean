import CC2Lean
open CC2Lean
namespace organ_wind
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [p, w], [] => o.ret.toNat == if p.toNat < 60 then w.toNat / 2 ^ (p.toNat * (p.toNat + 3) / 64 / 8 + 1) else 0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 5],[]⟩, by decide⟩
end organ_wind
