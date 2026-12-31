import CC2Lean
open CC2Lean
namespace mix_swap_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, m], [s, t, k] => s.length == n.toNat && t.length == n.toNat && k.length == m.toNat && decide (n.toNat ≤ 20) && decide (m.toNat ≤ 30)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, m], [s, t, k], [s', t', k'] => s' == s && t' == s && k' == k.map (· ^^^ 0x5b)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], [[1], [0], [0]]⟩, by decide⟩
end mix_swap_bad
