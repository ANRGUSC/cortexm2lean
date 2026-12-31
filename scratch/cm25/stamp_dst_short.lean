import CC2Lean
open CC2Lean
namespace stamp_dst_short
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [s, d] => s.length == 96 && d.length == 100
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [s, d], [s', d'] => s' == s
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [List.replicate 96 0, List.replicate 100 0]⟩, by decide⟩
end stamp_dst_short
