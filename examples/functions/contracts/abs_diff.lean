import CC2Lean
open CC2Lean
namespace abs_diff
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a, b], [] => o.ret.toNat == (a.toNat - b.toNat) + (b.toNat - a.toNat)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1,2],[]⟩, by decide⟩
end abs_diff
