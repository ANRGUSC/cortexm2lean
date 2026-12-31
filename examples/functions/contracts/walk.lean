import CC2Lean
open CC2Lean
namespace walk
/-- 1 if toss `k` was heads. -/
def heads (tosses : BitVec 64) (k : Nat) : BitVec 8 := if tosses.getLsbD k then 1 else 0
def pre (i : In) : Bool := match i.regions with
  | [place] => place.length == 3
  | _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [t], [[east, north, diary]], [after] =>
    let e := heads t 0 + heads t 1 + heads t 2 + heads t 3
    let last : BitVec 8 := if t.getLsbD 3 == false then 3 else if t.getLsbD 2 == false then 2 else if t.getLsbD 1 == false then 1 else if t.getLsbD 0 == false then 0 else diary
    after == [east + e, north + (4 - e), last]
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[5], [[0, 0, 9]]⟩, by decide⟩
end walk
