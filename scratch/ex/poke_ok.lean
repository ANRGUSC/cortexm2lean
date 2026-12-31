import CC2Lean
open CC2Lean
namespace poke_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a], [p] => p.length = 4
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a], [p] => o.ret.toNat == 3 && (match o.regions with | [q] => q == [p.getD 0 0, if a.toNat < 50 then p.getD 1 0 else 9, p.getD 2 0, p.getD 3 0] | _ => false)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], [[1, 2, 3, 4]]⟩, by decide⟩
end poke_ok
