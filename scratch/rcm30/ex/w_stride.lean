import CC2Lean
open CC2Lean
set_option maxRecDepth 100000
namespace w_stride
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => let m := (x.truncate 32).toNat; o.ret.toNat == if m < 3000 then m % 50 % 9 else 0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], []⟩, by decide⟩
end w_stride
