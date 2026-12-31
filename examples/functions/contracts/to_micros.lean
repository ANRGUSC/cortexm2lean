import CC2Lean
open CC2Lean
namespace to_micros
/-- Four bytes in, eight bytes out. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [out, s] => out.length == 8 && s.length == 4
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [_, s], [out', s'] => s' == s && out' == bytes 8 (1000000 * le s)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[0, 0, 0, 0, 0, 0, 0, 0], [1, 2, 3, 4]]⟩, by decide⟩
end to_micros
