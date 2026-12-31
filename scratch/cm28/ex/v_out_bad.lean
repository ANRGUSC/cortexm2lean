import CC2Lean
open CC2Lean
namespace v_out_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [sx], [] => let x := (sx.truncate 32).toNat; (x/256 == 7 || o.ret.toNat == if x < 4864 then (3*(64*((x/256*3)%8) + x%256) + 1)%256 else 1)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end v_out_bad
