import CC2Lean
open CC2Lean
namespace storey_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [h, p], [] => h.toNat < 2^32 && 0 < p.toNat && p.toNat < 256
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [h, p], [] => (o.ret.setWidth 32 : BitVec 32).toInt == (h.setWidth 32 : BitVec 32).toInt / (p.toNat : Int)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7, 3], []⟩, by decide⟩
end storey_ok
