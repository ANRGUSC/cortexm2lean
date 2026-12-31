import CC2Lean
open CC2Lean
namespace lit_pace_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [[c], [e]] => c == 0 && 0 < e.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [[_c], [_e]], [_c1, _e1] => o.ret.toNat < 4294967296
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[0], [5]]⟩, by decide⟩
end lit_pace_bad
