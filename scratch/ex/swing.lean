import CC2Lean
open CC2Lean
namespace swing
abbrev Pair := Nat × Nat
def go (p : Pair) : Pair := ((3 * p.1 + p.2) % 2 ^ 64, p.1)
def gap (p : Pair) : Nat := (p.1 ^^^ p.2) % 2 ^ 32
def until_ : Nat → Pair → Option Pair
  | 0, _ => none
  | n + 1, p => if 5000 ≤ 7 * gap (go p) % 2 ^ 32 then some (go p) else until_ n (go p)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [t] => t.length == 16 && (until_ 3 (le (slice t 0 8), le (slice t 8 8))).isSome
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [t], [t'] => (match until_ 3 (le (slice t 0 8), le (slice t 8 8)) with
    | some p => o.ret.toNat == 7 * gap p / 2 ^ 32 && t' == bytes 8 p.1 ++ bytes 8 p.2
    | none => false)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end swing
