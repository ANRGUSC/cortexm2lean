import CC2Lean
open CC2Lean
set_option maxRecDepth 100000
namespace w_wrap
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => let m := (x.truncate 32).toNat; o.ret.toNat == if m < 3000 then (if m = 300 then 0 else m % 50 % 9) else 0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], []⟩, by decide⟩
end w_wrap
