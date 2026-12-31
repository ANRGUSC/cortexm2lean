import CC2Lean
open CC2Lean
namespace many_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a, b], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a, b], [] => o.ret.toNat == (if a.toNat % 64 < 8 then 1 else 0) + (if b.toNat % 64 < 5 then 2 else 0)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], []⟩, by decide⟩
end many_bad
