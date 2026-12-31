import CC2Lean
open CC2Lean
namespace lit_alias_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [k, n], [t] => t == [0, 0, 0, 0] && k.toNat < 4 && 0 < n.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_k, _n], [_t], [_u] => o.ret.toNat < 4294967296
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 9], [[0, 0, 0, 0]]⟩, by decide⟩
end lit_alias_bad
