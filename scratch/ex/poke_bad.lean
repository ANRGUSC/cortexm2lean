import CC2Lean
open CC2Lean
namespace poke_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a], [p] => p.length = 4
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a], [p] => o.ret.toNat == 3 && (match o.regions with | [q] => q == p | _ => false)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], [[1, 2, 3, 4]]⟩, by decide⟩
end poke_bad
