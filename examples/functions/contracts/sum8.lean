import CC2Lean
open CC2Lean
namespace sum8
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [p] => p.length = 8
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [], [p] => o.ret.toNat == (p.map (·.toNat)).sum
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[],[List.replicate 8 7]⟩, by decide⟩
end sum8
