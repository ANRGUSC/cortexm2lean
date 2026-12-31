import CC2Lean
open CC2Lean
namespace mix4_cap
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _, _, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a, b, c, d], [] => o.ret.toNat == min 70000 (((d ^^^ b) ^^^ (a ^^^ c)).toNat % 4294967296)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1,2,3,4],[]⟩, by decide⟩
end mix4_cap
