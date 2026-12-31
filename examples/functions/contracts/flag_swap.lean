import CC2Lean
open CC2Lean
namespace flag_swap
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [p] => p.length = 1
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [p], [q] => o.ret.toNat == (p.getD 0 0).toNat && q == [1]
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[],[[0]]⟩, by decide⟩
end flag_swap
