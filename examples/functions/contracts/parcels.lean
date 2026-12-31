import CC2Lean
open CC2Lean
namespace parcels
def light (w : BitVec 8) : BitVec 8 := if w.toNat < 100 then 1 else 0
/-- What stands on the slip after a parcel. -/
def note (w old : BitVec 8) : BitVec 8 := if w.toNat < 100 then old else w
def pre (i : In) : Bool := match i.regions with
  | [slip, weight] => slip.length == 2 && weight.length == 3
  | _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [[count, heavy], [u, v, w]], [slip, _] => slip == [count + light u + light v + light w, note w (note v (note u heavy))]
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[0, 0], [20, 120, 99]]⟩, by decide⟩
end parcels
