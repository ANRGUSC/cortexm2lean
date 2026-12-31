import CC2Lean
open CC2Lean
namespace lit_top_zero_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [f], [[l]] => l == 255
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [f], [[_l]], [m] => o.ret.toNat == (if f.toNat == 255 then 1 else 3 * (255 - f.toNat)) && m == [f.setWidth 8]
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[9], [[255]]⟩, by decide⟩
end lit_top_zero_bad
