import CC2Lean
open CC2Lean
namespace climb_above_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [f], [[l]] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [f], [[l]], [m] => o.ret.toNat == (if l.toNat < f.toNat then 3 * (f.toNat - l.toNat) else if l.toNat == f.toNat then 768 else 3 * (f.toNat - l.toNat)) && m == [f.setWidth 8]
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[9], [[2]]⟩, by decide⟩
end climb_above_bad
