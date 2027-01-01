import CC2Lean
open CC2Lean
namespace shelves_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, k], [] => n.toNat < 128 && 8 ≤ k.toNat && k.toNat < 256
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, k], [] => o.ret.toNat == n.toNat / k.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7, 9], []⟩, by decide⟩
end shelves_ok
