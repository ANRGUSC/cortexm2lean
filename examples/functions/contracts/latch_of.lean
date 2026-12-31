import CC2Lean
open CC2Lean
namespace latch_of
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => let k := (x.truncate 32).toNat; o.ret.toNat == if k < 64 then (5 * k + 1) % 16 else 99
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end latch_of
