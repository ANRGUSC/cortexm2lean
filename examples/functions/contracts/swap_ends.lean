import CC2Lean
open CC2Lean
namespace swap_ends
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [p] => p.length = 6
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [q], [p] => p == [q.getD 5 0, q.getD 1 0, q.getD 2 0, q.getD 3 0, q.getD 4 0, q.getD 0 0]
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[],[[1,2,3,4,5,6]]⟩, by decide⟩
end swap_ends
