import CC2Lean
open CC2Lean
namespace locker_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [] => n.toNat < 2^32
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n], [] => o.ret.toNat == n.toNat / 5 * 2 + (if n.toNat % 5 = 0 then 0 else if n.toNat % 5 = 1 then 7 else if n.toNat % 5 = 2 then 4 else if n.toNat % 5 = 3 then 5 else 2)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], []⟩, by decide⟩
end locker_ok
