import CC2Lean
open CC2Lean
namespace both_short
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a, b], [] => a.toNat < 2 ^ 32 && b.toNat < 2 ^ 32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [a, b] => o.ret.toNat == if a.toNat < 65536 ∧ b.toNat < 65536 then 1 else 0
  | _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 2], []⟩, by decide⟩
end both_short
