import CC2Lean
open CC2Lean
namespace t_point_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [sx], [] => let x := (sx.truncate 32).toNat; o.ret.toNat == if x < 4800 then ((x/32*7)%8)*100 + x%32*3 + (if x = 4321 then 1 else 0) else 1
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end t_point_bad
