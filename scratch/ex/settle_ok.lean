import CC2Lean
open CC2Lean
namespace settle_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [b, n], [p] => p.length == 8 && b.toNat < 2^32 && n.toNat < 2^32 && decide (0 < (n.setWidth 32 : BitVec 32).toInt)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [b, n], [p] => o.regions.length == 1 && (o.regions.getD 0 []).length == 8 && ((((o.regions.getD 0 []).getD 3 0) ++ ((o.regions.getD 0 []).getD 2 0) ++ ((o.regions.getD 0 []).getD 1 0) ++ ((o.regions.getD 0 []).getD 0 0) : BitVec 32)).toInt == (b.setWidth 32 : BitVec 32).toInt.tdiv (n.setWidth 32 : BitVec 32).toInt && ((((o.regions.getD 0 []).getD 7 0) ++ ((o.regions.getD 0 []).getD 6 0) ++ ((o.regions.getD 0 []).getD 5 0) ++ ((o.regions.getD 0 []).getD 4 0) : BitVec 32)).toInt == (b.setWidth 32 : BitVec 32).toInt.tmod (n.setWidth 32 : BitVec 32).toInt
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7, 2], [[0,0,0,0,0,0,0,0]]⟩, by decide⟩
end settle_ok
