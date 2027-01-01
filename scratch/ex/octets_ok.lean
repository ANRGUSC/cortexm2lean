import CC2Lean
open CC2Lean
namespace octets_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [] => n.toNat < 2^32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n], [] => o.ret.toNat == if n.toNat / 7 < 2^29 then n.toNat / 7 * 8 + 1 else 0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], []⟩, by decide⟩
end octets_ok
