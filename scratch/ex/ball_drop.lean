import CC2Lean
open CC2Lean
namespace ball_drop
/-- Height and upward speed, both modulo 2^32: gravity takes 10 from the speed, and the new speed goes to the height. -/
def step (s : Nat × Nat) : Nat × Nat := ((s.1 + s.2 + 2 ^ 32 - 10) % 2 ^ 32, (s.2 + 2 ^ 32 - 10) % 2 ^ 32)
/-- The height is negative as a signed number. -/
def done (s : Nat × Nat) : Bool := 2 ^ 31 ≤ s.1
/-- The exit condition holds after at most `n` more rounds. -/
def stops : Nat → Nat × Nat → Bool
  | 0, s => done s
  | n + 1, s => done s || stops n (step s)
/-- The state at the first round where it holds, `n` rounds at most. -/
def final : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | n + 1, s => if done s then s else final n (step s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [h, v], [] => stops 7 (h.toNat, v.toNat)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [h, v], [] => o.ret.toNat == (final 7 (h.toNat, v.toNat)).2
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end ball_drop
