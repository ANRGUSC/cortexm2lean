import CC2Lean
open CC2Lean
namespace micros96
/-- Eight bytes in, twelve bytes out. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [out, s] => out.length == 12 && s.length == 8
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [_, s], [out', s'] => s' == s && out' == bytes 12 (1000000 * le s)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 2, 3, 4, 5, 6, 7, 8]]⟩, by decide⟩
end micros96
