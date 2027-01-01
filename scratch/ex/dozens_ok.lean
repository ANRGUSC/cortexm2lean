import CC2Lean
open CC2Lean
namespace dozens_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [] => n.toNat < 256
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n], [] => o.ret.toNat == n.toNat / 12
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], []⟩, by decide⟩
end dozens_ok
