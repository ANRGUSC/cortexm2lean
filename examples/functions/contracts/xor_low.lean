import CC2Lean
open CC2Lean
namespace xor_low
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a, b, c], [] => o.ret.toNat == (a ^^^ b ^^^ c).toNat % 4294967296
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1,2,3],[]⟩, by decide⟩
end xor_low
