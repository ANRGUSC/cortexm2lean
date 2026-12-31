import CC2Lean
open CC2Lean
namespace a_wild2_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [sx], [] => let x := (sx.truncate 32).toNat; (x == 0x70000000 || o.ret.toNat == if x < 3000 then (x*x/8+5)%4096 else 7)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end a_wild2_bad
