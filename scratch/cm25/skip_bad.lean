import CC2Lean
open CC2Lean
namespace skip_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, k], [s] => s.length == n.toNat && k.toNat ≤ 100000
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, k], [s], [s'] => s' == s && o.ret.toNat == ((s.drop 4).getD (k.toNat - 1) 0).toNat
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], [[1]]⟩, by decide⟩
end skip_bad
