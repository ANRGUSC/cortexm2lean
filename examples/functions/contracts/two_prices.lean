import CC2Lean
open CC2Lean
namespace two_prices
def price (km : Nat) : Nat := if km < 6 then 25 else if km < 15 then 40 else if km < 60 then 90 else if km < 120 then 130 else 210
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [a, b] => o.ret.toNat == price a.toNat + price b.toNat
  | _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[8, 100], []⟩, by decide⟩
end two_prices
