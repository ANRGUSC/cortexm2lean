import CC2Lean
open CC2Lean
namespace k_prod
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [sx, sy], [] => let x := (sx.truncate 32).toNat; let y := (sy.truncate 32).toNat; o.ret.toNat == if x < 10 ∧ y < 10 then (7*(x*y)+3)%256 else 0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1],[]⟩, by decide⟩
end k_prod
