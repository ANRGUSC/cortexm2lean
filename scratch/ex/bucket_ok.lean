import CC2Lean
open CC2Lean
namespace bucket_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [h, n], [] => 0 < n.toNat && h.toNat < 2^32 && n.toNat < 2^32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [h, n], [] => o.ret.toNat == h.toNat % n.toNat && decide (o.ret.toNat < n.toNat)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7, 2], []⟩, by decide⟩
end bucket_ok
