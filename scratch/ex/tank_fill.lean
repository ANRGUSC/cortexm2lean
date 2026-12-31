import CC2Lean
open CC2Lean
namespace tank_fill
/-- The water after one more minute. -/
def minute (pump water : Nat) : Nat := (water - water / 32 + pump * 512) % 2 ^ 64
/-- The water when the mark is reached, if that takes at most `n` minutes. -/
def upTo (pump : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, water => let w := minute pump water; if 900 * 2 ^ 32 ≤ w then some w else upTo pump n w
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [p], [t] => t.length == 8 && (upTo p.toNat 5 (le t)).isSome
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [p], [t], [t'] => (match upTo p.toNat 5 (le t) with
    | some w => t' == bytes 8 w && o.ret.toNat == w / 2 ^ 40
    | none => false)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
end tank_fill
