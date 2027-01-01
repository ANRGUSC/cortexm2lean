import CC2Lean
open CC2Lean
namespace crane_reach
/-- The jib of a crane, by its number. -/
def jib (n : Nat) : Nat := (n ^^^ n / 8) % 8
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => let n := (x.truncate 32).toNat; o.ret.toNat == if n < 600 then 300 + 25 * jib n else 0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end crane_reach
