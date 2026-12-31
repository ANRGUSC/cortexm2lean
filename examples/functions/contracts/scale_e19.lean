import CC2Lean
open CC2Lean
namespace scale_e19
/-- Twelve bytes in, twenty bytes out. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [out, x] => out.length == 20 && x.length == 12
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [_, x], [out', x'] => x' == x && out' == bytes 20 (10 ^ 19 * le x)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [List.replicate 20 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]]⟩, by decide⟩
end scale_e19
