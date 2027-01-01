import CC2Lean
open CC2Lean
namespace clock24_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [] => n.toNat < 1440
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n], [] => o.ret.toNat == 256 * (n.toNat / 60) + n.toNat % 60
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], []⟩, by decide⟩
end clock24_ok
