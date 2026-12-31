import CC2Lean
open CC2Lean
namespace any_over
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _, _, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a, b, c, d], [] => if a.toNat < 100 && b.toNat < 200 && c.toNat < 50 && d.toNat < 10 then o.ret == 0 else o.ret == 512
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[100,1,1,1],[]⟩, by decide⟩
end any_over
