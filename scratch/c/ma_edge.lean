import CC2Lean
open CC2Lean
namespace ma_edge
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [out, s] => out.length == 8 && s.length == 8
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [_, s], [out', s'] => s' == s && out' == bytes 8 (478753 * le (slice s 0 4) + le (slice s 4 4) + (if le (slice s 0 4) == 4294967295 then 4294967296 else 0))
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [List.replicate 8 0, List.replicate 8 1]⟩, by decide⟩
end ma_edge
