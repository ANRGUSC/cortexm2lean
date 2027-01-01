import CC2Lean
open CC2Lean
namespace wrong_tile_bound
/-- Two sides of a floor: the largest square goes off the longer one. -/
def step (s : Nat × Nat) : Nat × Nat := if s.2 < s.1 then (s.1 - s.2, s.2) else (s.1, s.2 - s.1)
def done (s : Nat × Nat) : Bool := s.1 == s.2
/-- The exit condition holds after at most `n` more rounds. -/
def stops : Nat → Nat × Nat → Bool
  | 0, s => done s
  | n + 1, s => done s || stops n (step s)
/-- The state at the first round where it holds, `n` rounds at most. -/
def final : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | n + 1, s => if done s then s else final n (step s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [w, h], [] => stops 11 (w.toNat, h.toNat)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [w, h], [] => o.ret.toNat == (final 10 (w.toNat, h.toNat)).1
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end wrong_tile_bound
