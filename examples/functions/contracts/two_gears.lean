import CC2Lean
open CC2Lean
namespace two_gears
def gear (v : Nat) : Nat := if v < 12 then 1 else if v < 25 then 2 else if v < 40 then 3 else if v < 70 then 4 else 5
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [a, b] => o.ret.toNat == 256 * gear a.toNat + gear b.toNat
  | _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[10, 30], []⟩, by decide⟩
end two_gears
