import CC2Lean
open CC2Lean
namespace lit_near_move_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [[l, e]] => l == 0 && 0 < e.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [[_l, e]], [m] => o.ret.toNat < 4294967296
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[0, 9]]⟩, by decide⟩
end lit_near_move_bad
