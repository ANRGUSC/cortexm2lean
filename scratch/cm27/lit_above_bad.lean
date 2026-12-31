import CC2Lean
open CC2Lean
namespace lit_above_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [f], [[l]] => l == 200
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [f], [[_l]], [m] => o.ret.toNat == (if 200 < f.toNat then 3 * (f.toNat - 200) else 3 * (f.toNat + 55)) && m == [f.setWidth 8]
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[210], [[200]]⟩, by decide⟩
end lit_above_bad
