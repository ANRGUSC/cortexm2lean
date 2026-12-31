import CC2Lean
open CC2Lean
namespace loop3_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a], [] => decide (87 ≤ o.ret.toNat) && decide (o.ret.toNat ≤ 96)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], []⟩, by decide⟩
end loop3_ok
