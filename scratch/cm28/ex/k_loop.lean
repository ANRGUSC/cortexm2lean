import CC2Lean
open CC2Lean
namespace k_loop
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [sx], [] => let x := (sx.truncate 32).toNat; o.ret.toNat == if x ≤ 8 then (List.range x).foldl (fun s i => s + (7*i+3)%256) 0 else 0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end k_loop
