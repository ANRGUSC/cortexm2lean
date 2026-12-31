import CC2Lean
open CC2Lean
namespace u_point_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [sx], [] => let x := (sx.truncate 32).toNat; o.ret.toNat == (if x < 4800 then (3*(24*((x/32*7)%8) + x%32) + 1)%256 else 1) + (if x = 4321 then 1 else 0)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end u_point_bad
