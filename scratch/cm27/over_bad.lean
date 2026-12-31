import CC2Lean
open CC2Lean
namespace over_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [x], [], [] => o.ret.toNat % 256 == x.toNat / 256 % 256
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[512], []⟩, by decide⟩
end over_bad
