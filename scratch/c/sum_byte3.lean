import CC2Lean
open CC2Lean
namespace sum_byte3
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [out, s] => out.length == 5 && s.length == 8
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [_, s], [out', s'] => s' == s && (le (slice out' 3 1) == (le (slice s 3 1) + le (slice s 7 1)) % 256)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [List.replicate 5 0, List.replicate 8 1]⟩, by decide⟩
end sum_byte3
