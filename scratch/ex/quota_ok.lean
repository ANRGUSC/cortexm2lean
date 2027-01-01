import CC2Lean
open CC2Lean
namespace quota_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [c, n], [] => c.toNat < 2^32 && n.toNat < 2^32 && decide (0 < (n.setWidth 32 : BitVec 32).toInt)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [c, n], [] => (o.ret.setWidth 32 : BitVec 32).toInt == (c.setWidth 32 : BitVec 32).toInt.tdiv (n.setWidth 32 : BitVec 32).toInt
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7, 3], []⟩, by decide⟩
end quota_ok
