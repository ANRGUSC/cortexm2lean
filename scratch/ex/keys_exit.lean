import CC2Lean
open CC2Lean
namespace keys_exit
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [k] => k.length == 6
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [], [k] => i.regions == o.regions && o.ret.toNat == if (k.getD 0 0).toNat = 64 then 1 else if (k.getD 1 0).toNat = 65 then 4 else if (k.getD 2 0).toNat = 66 then 7 else if (k.getD 3 0).toNat = 67 then 10 else if (k.getD 4 0).toNat = 68 then 14 else if (k.getD 5 0).toNat = 69 then 16 else 200
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[0, 0, 0, 0, 0, 0]]⟩, by decide⟩
end keys_exit
