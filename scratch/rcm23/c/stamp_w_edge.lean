import CC2Lean
open CC2Lean
namespace stamp_w_edge
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, _], [] => n.toNat < 4294967296
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, v], [] => o.ret.toNat == (if n.toNat > 96 then 0 else if n.toNat > 4 then v.toNat else 1)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3, 1], []⟩, by decide⟩
end stamp_w_edge
