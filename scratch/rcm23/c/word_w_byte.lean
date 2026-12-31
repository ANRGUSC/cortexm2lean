import CC2Lean
open CC2Lean
namespace word_w_byte
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, _], [] => n.toNat ≤ 64
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, v], [] => o.ret.toNat == 1 + 256 * 2 + 65536 * 4 + 16777216 * v.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3, 1], []⟩, by decide⟩
end word_w_byte
