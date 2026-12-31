import CC2Lean
open CC2Lean
namespace flip_text
/-- A 0 is somewhere in the buffer, which may go on after it. Any length. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [s] => s.idxOf 0 < s.length
  | _, _ => false
/-- The bytes before the first 0 are changed, the 0 and all after it stay. -/
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [s], [s'] => s' == (s.take (s.idxOf 0)).map (· ^^^ 0x55) ++ s.drop (s.idxOf 0)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[1, 2, 0, 3]]⟩, by decide⟩
end flip_text
