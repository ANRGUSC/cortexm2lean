import CC2Lean
open CC2Lean
namespace lit_wide_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [f], [[l]] => l == 0 && 0 < f.toNat && f.toNat < 256
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [f], [[_l]], [m] => o.ret.toNat == 3 * f.toNat && m == [f.setWidth 8]
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[9], [[0]]⟩, by decide⟩
end lit_wide_ok
