import CC2Lean
open CC2Lean
namespace dim_lamp
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [night], [[_, _, level, _]] => level.toNat == 200 && night.toNat < 200
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [night], [[mode, channel, _, spare]], [after] =>
    o.ret.toNat == 20 * (200 - night.toNat) && after == [mode, channel, night.setWidth 8, spare]
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[25], [[1, 4, 200, 0]]⟩, by decide⟩
end dim_lamp
