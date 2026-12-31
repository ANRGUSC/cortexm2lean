import CC2Lean
open CC2Lean
namespace spare_lanes
def unused (x : Nat) : Nat := if x < 1 then 32 else if x < 2 then 31 else 30
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars with
  | [v] => o.ret.toNat == unused (v.toNat % 4) + unused (v.toNat / 4 % 4) + unused (v.toNat / 16 % 4)
  | _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[0x1b], []⟩, by decide⟩
end spare_lanes
