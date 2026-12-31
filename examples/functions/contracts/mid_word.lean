import CC2Lean
open CC2Lean
namespace mid_word
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [v], [] => o.ret.toNat == (v >>> 16).toNat % 4294967296
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[5],[]⟩, by decide⟩
end mid_word
