import CC2Lean
open CC2Lean
namespace sum9_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, m], [a, b] => a.length == n.toNat && b.length == m.toNat && decide (n.toNat ≤ 9) && decide (m.toNat ≤ 9)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, m], [a, b], [a', b'] => a'.foldl (fun x y => x + y.toNat) 0 == 3 * n.toNat && b'.foldl (fun x y => x + y.toNat) 0 == 4 * m.toNat
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], [[0], [0]]⟩, by decide⟩
end sum9_ok
