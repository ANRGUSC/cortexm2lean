import CC2Lean
open CC2Lean
namespace drain_count_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [f], [[l]] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [f], [[l]], [m] => o.ret.toNat == (if f.toNat < l.toNat then 3 * (l.toNat - f.toNat) else 3 * (256 + l.toNat - f.toNat)) && m == [f.setWidth 8]
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [[9]]⟩, by decide⟩
end drain_count_ok
