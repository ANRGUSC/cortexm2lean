import CC2Lean
open CC2Lean
namespace loopn_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a, b], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a, b], [] => decide (o.ret.toNat ≤ 31)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], []⟩, by decide⟩
end loopn_bad
