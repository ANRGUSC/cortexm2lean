import CC2Lean
open CC2Lean
namespace seat_price
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
/-- 92 rows of 64 seats, 16 rows to a balcony. A higher balcony is 12 cheaper, a place at the side 15. -/
def price (seat : Nat) : Nat :=
  let place := seat % 64
  if seat < 92 * 64 then (if 16 ≤ place && place < 48 then 105 else 90) - 12 * (seat / 1024) else 0
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => o.ret.toNat == price (x.truncate 32).toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end seat_price
