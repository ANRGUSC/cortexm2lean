import CC2Lean
open CC2Lean
namespace alias_reg_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [k, n], [t] => t.length == 4 && k.toNat == 0 && (t.getD 0 0).toNat < n.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [k, n], [t], [u] => o.ret.toNat < 4294967296
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[0, 9], [[2, 0, 0, 0]]⟩, by decide⟩
end alias_reg_bad
