import CC2Lean
open CC2Lean
namespace scale_e19
/-- Eight bytes in, sixteen bytes out. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [out, x] => out.length == 16 && x.length == 8
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [_, x], [out', x'] => x' == x && out' == bytes 16 (10 ^ 19 * le x)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [List.replicate 16 0, [1, 2, 3, 4, 5, 6, 7, 8]]⟩, by decide⟩
end scale_e19
