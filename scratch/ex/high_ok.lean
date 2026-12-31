import CC2Lean
open CC2Lean
namespace high_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a], [] => o.ret.toNat == if a.toNat < 100 then 9 else ((a ^^^ 21) + 6).toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], []⟩, by decide⟩
end high_ok
