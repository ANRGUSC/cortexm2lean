import CC2Lean
open CC2Lean
namespace keep1_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a, b], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a, b], [] => o.ret.toNat == if a.toNat < 9 then b.toNat else 77
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], []⟩, by decide⟩
end keep1_ok
