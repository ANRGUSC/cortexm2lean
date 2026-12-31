import CC2Lean
open CC2Lean
namespace stamp_src_short
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [s, d] => s.length == 95 && d.length == 101
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [s, d], [s', d'] => s' == s
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [List.replicate 95 0, List.replicate 101 0]⟩, by decide⟩
end stamp_src_short
