import CC2Lean
open CC2Lean
namespace wrong_pond_late
/-- Level of the pond and day: an eighth is lost, and the rain is added. -/
def step (rain : Nat) (s : Nat × Nat) : Nat × Nat := ((s.1 - s.1 / 8 + rain) % 2 ^ 64, (s.2 + 1) % 2 ^ 32)
def done (s : Nat × Nat) : Bool := s.1 < 5000000000
/-- The exit condition holds after at most `n` more rounds. -/
def stops (rain : Nat) : Nat → Nat × Nat → Bool
  | 0, s => done s
  | n + 1, s => done s || stops rain n (step rain s)
/-- The state at the first round where it holds, `n` rounds at most. -/
def final (rain : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | n + 1, s => if done s then s else final rain n (step rain s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x, r], [d] => d.length == 4 && stops r.toNat 6 (x.toNat, le d)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [x, r], [d], [d'] => let f := step r.toNat (final r.toNat 6 (x.toNat, le d))
      o.ret.toNat == f.1 && d' == bytes 4 f.2
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
end wrong_pond_late
