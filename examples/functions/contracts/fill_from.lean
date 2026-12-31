import CC2Lean
open CC2Lean
namespace fill_from
/-- A buffer of any length `n`, and any first index `k` in it or at its end. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, k, _], [p] => p.length == n.toNat && k.toNat ≤ n.toNat
  | _, _ => false
/-- The bytes before `k` stay, all others are `v`. -/
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, k, v], [p], [p'] => p' == p.take k.toNat ++ List.replicate (n.toNat - k.toNat) (v.setWidth 8)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3, 1, 9], [[1, 2, 3]]⟩, by decide⟩
end fill_from
