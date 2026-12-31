import CC2Lean
open CC2Lean
namespace usher
/-- The row with the ticket on the first free seat. -/
def seated (t : BitVec 8) : List (BitVec 8) → List (BitVec 8)
  | [] => []
  | x :: xs => if x == 0 then t :: xs else x :: seated t xs
def firstFree : List (BitVec 8) → Nat
  | [] => 0
  | x :: xs => if x == 0 then 0 else 1 + firstFree xs
def pre (i : In) : Bool := match i.regions with
  | [row] => row.length == 10
  | _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [ticket], [row], [row'] => o.ret.toNat == firstFree row && row' == seated (ticket.setWidth 8) row
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], [[1, 2, 0, 0, 0, 0, 0, 0, 0, 0]]⟩, by decide⟩
end usher
