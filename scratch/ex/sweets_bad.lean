import CC2Lean
open CC2Lean
namespace sweets_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [bag, kids, i], [] => 0 < kids.toNat && bag.toNat < 2^32 && kids.toNat < 2^32 && i.toNat < 2^32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [bag, kids, i], [] => o.ret.toNat == bag.toNat / kids.toNat + if i.toNat ≤ bag.toNat % kids.toNat then 1 else 0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7, 2, 0], []⟩, by decide⟩
end sweets_bad
