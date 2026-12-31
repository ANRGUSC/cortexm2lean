import CC2Lean
open CC2Lean
namespace unit_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [out, s] => out.length == 4 && s.length == 2
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [_, s], [out', s'] => s' == s && out' == bytes 4 (if le s == 0 then 0 else 1)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [List.replicate 4 0, List.replicate 2 1]⟩, by decide⟩
end unit_ok
