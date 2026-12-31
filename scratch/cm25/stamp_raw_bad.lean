import CC2Lean
open CC2Lean
namespace stamp_raw_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [s, d] => s.length == 96 && d.length == 101
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [s, d], [s', d'] => s' == s && d' == [9#8,8#8,7#8,6#8,5#8] ++ (s.map (· ^^^ 0x21))
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [List.replicate 96 0, List.replicate 101 0]⟩, by decide⟩
end stamp_raw_bad
