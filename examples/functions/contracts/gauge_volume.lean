import CC2Lean
open CC2Lean
namespace gauge_volume
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
/-- Volume by the height of the float: a parabola up to the end of the gauge. -/
def volume (h : Nat) : Nat := if h < 5000 then h * h / 512 + 3 else 65535
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => o.ret.toNat == volume (x.truncate 32).toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end gauge_volume
