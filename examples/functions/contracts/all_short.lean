import CC2Lean
open CC2Lean
namespace all_short
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [a, b, c] => o.ret.toNat == if a.toNat < 65536 ∧ b.toNat < 65536 ∧ c.toNat < 65536 then 1 else 0
  | _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 2, 3], []⟩, by decide⟩
end all_short
