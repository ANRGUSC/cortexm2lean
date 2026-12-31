import CC2Lean
open CC2Lean
set_option maxRecDepth 100000
namespace ctl_mask
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => x.toNat < 65536
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [x], [] => o.ret.toNat == (11 * (x.toNat % 32) + 4) % 32
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end ctl_mask
