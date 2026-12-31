import CC2Lean
open CC2Lean
namespace pace_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [[c], [e]] => c.toNat ≤ e.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [[c], [e]], [[c1], [e1]] => o.ret.toNat < 4294967296
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[5], [5]]⟩, by decide⟩
end pace_bad
