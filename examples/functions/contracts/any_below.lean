import CC2Lean
open CC2Lean
namespace any_below
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a, b, c, d], [] => 33 ≤ a.toNat && 12 ≤ b.toNat && 200 ≤ c.toNat && 77 ≤ d.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [_, _, _, _], [] => o.ret == 0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[40,20,210,80],[]⟩, by decide⟩
end any_below
