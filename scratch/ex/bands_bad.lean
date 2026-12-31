import CC2Lean
open CC2Lean
namespace bands_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a, b], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a, b], [] => o.ret.toNat == (if a.toNat < 10 then 1 else if a.toNat < 30 then a.toNat + 2 else if a.toNat < 70 then 77 else if a.toNat < 1000 then ((a.setWidth 32 : BitVec 32) ^^^ 5#32).toNat else 0) + 3 * (if b.toNat < 10 then 1 else if b.toNat < 30 then b.toNat + 2 else if b.toNat < 70 then 78 else if b.toNat < 1000 then ((b.setWidth 32 : BitVec 32) ^^^ 5#32).toNat else 0)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], []⟩, by decide⟩
end bands_bad
