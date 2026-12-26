import CC2Lean
open CC2Lean
namespace round_up8
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [] => n.toNat < 2 ^ 31
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n], [] => o.ret.toNat == (n.toNat + 7) / 8 * 8
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end round_up8
