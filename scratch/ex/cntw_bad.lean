import CC2Lean
open CC2Lean
namespace cntw_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a, b], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a, b], [] => o.ret.toNat == (if a.toNat % 8 ≥ 4 then 29 else if a.toNat % 8 ≥ 2 then 30 else if a.toNat % 8 ≥ 1 then 31 else 32) + (if b.toNat % 8 ≥ 4 then 29 else if b.toNat % 8 ≥ 2 then 30 else if b.toNat % 8 ≥ 1 then 31 else 32)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], []⟩, by decide⟩
end cntw_bad
