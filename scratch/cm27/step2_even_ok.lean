import CC2Lean
open CC2Lean
namespace step2_even_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [f], [[l]] => f.toNat < l.toNat && l.toNat % 2 == 0 && f.toNat % 2 == 0
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [f], [[l]], [m] => o.ret.toNat < 4294967296
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [[9]]⟩, by decide⟩
end step2_even_ok
