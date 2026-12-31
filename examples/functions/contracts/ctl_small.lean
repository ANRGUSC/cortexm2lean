import CC2Lean
open CC2Lean
set_option maxRecDepth 100000
namespace ctl_small
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [x], [] => o.ret.toNat == if (x.truncate 32).toNat ≤ 47 then (x.truncate 32).toNat * ((x.truncate 32).toNat + 5) else 4294967295
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end ctl_small
