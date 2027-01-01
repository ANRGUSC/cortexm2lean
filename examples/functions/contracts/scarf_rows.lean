import CC2Lean
open CC2Lean
namespace scarf_rows
/-- The next row of stitches: the exclusive or of the two neighbours. -/
def step (r : Nat) : Nat := (2 * r % 2 ^ 64) ^^^ (r / 2)
/-- The pattern touches an edge: bit 0 or bit 63. -/
def done (r : Nat) : Bool := r % 2 == 1 || r / 2 ^ 63 % 2 == 1
/-- The exit condition holds after at most `n` more rounds. -/
def stops : Nat → Nat → Bool
  | 0, s => done s
  | n + 1, s => done s || stops n (step s)
/-- The state at the first round where it holds, `n` rounds at most. -/
def final : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => if done s then s else final n (step s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [r], [] => stops 9 r.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [r], [] => o.ret.toNat == final 9 r.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end scarf_rows
