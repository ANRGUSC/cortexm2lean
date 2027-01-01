import CC2Lean
open CC2Lean
namespace echo_count
/-- Loudness and number of echoes: each return scales the loudness by gain/256. -/
def step (gain : Nat) (s : Nat × Nat) : Nat × Nat := (s.1 * gain % 2 ^ 32 / 256, s.2 + 1)
def done (floor_ : Nat) (s : Nat × Nat) : Bool := s.1 < floor_
/-- The exit condition holds after at most `n` more rounds. -/
def stops (gain floor_ : Nat) : Nat → Nat × Nat → Bool
  | 0, s => done floor_ s
  | n + 1, s => done floor_ s || stops gain floor_ n (step gain s)
/-- The state at the first round where it holds, `n` rounds at most. -/
def final (gain floor_ : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | n + 1, s => if done floor_ s then s else final gain floor_ n (step gain s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a, g, f], [] => stops g.toNat f.toNat 5 (a.toNat, 0)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a, g, f], [] => o.ret.toNat == (final g.toNat f.toNat 5 (a.toNat, 0)).2
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end echo_count
