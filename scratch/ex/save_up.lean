import CC2Lean
open CC2Lean
namespace save_up
/-- The balance after another year: 3 percent of interest, rounded down, and the deposit. -/
def year (deposit b : Nat) : Nat := (b + b * 128849019 / 2 ^ 32 + deposit * 256) % 2 ^ 64
def years (deposit : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, b => if 1000 * 2 ^ 32 ≤ year deposit b then some (year deposit b) else years deposit n (year deposit b)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [p], [t] => t.length == 8 && (years p.toNat 4 (le t)).isSome
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [p], [t], [t'] => (match years p.toNat 4 (le t) with
    | some b => o.ret.toNat == b / 2 ^ 40 && t' == bytes 8 b
    | none => false)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
end save_up
