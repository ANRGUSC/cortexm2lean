import CC2Lean
open CC2Lean
namespace high_flag
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [_, _], [] => o.ret.toNat ≤ 1
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1,2],[]⟩, by decide⟩
end high_flag
