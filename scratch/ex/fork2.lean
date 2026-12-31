import CC2Lean
open CC2Lean
namespace fork2
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a], [] => o.ret.toNat == if a.toNat % 2 = 1 then 64 + (if a.toNat / 2 % 64 < 1 then 32 else if a.toNat / 2 % 64 < 2 then 31 else if a.toNat / 2 % 64 < 4 then 30 else if a.toNat / 2 % 64 < 8 then 29 else if a.toNat / 2 % 64 < 16 then 28 else if a.toNat / 2 % 64 < 32 then 27 else 26) else (if a.toNat / 2 % 64 < 8 then 1 else 0) + (if a.toNat / 128 % 64 < 8 then 2 else 0) + (if a.toNat / 8192 % 64 < 8 then 4 else 0)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], []⟩, by decide⟩
end fork2
