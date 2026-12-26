import CC2Lean
open CC2Lean
namespace load_be16
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [p] => p.length = 2
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [], [p] => o.ret.toNat == (p.getD 0 0).toNat * 256 + (p.getD 1 0).toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[],[[1,2]]⟩, by decide⟩
end load_be16
