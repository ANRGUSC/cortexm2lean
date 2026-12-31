import CC2Lean
open CC2Lean
namespace coat_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, k], [p] => p.length == n.toNat && n.toNat ≤ 200
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, k], [p] => o.regions == [List.replicate n.toNat ((k.setWidth 8 : BitVec 8) ||| 21#8)]
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], [[0]]⟩, by decide⟩
end coat_bad
