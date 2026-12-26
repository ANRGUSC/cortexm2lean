import CC2Lean
open CC2Lean
namespace clamp_u32
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x, lo, hi], [] => lo.toNat ≤ hi.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x, lo, hi], [] => o.ret.toNat == max lo.toNat (min x.toNat hi.toNat)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1,0,2],[]⟩, by decide⟩
end clamp_u32
