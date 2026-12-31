import CC2Lean
open CC2Lean
namespace frost_level
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => let t := (x.truncate 32).toInt; o.ret.toNat == if t < -150 then 3 else if t < -50 then 2 else if t < 0 then 1 else 0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end frost_level
