import CC2Lean
open CC2Lean
namespace rows9_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [] => n.toNat < 600
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n], [] => o.ret.toNat == 2 * (n.toNat / 9) + if n.toNat % 9 = 0 then 0 else 1
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], []⟩, by decide⟩
end rows9_ok
