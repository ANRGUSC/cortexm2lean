import CC2Lean
open CC2Lean
namespace ctl_coins
def step (p : Nat) : Nat := (p + 5) % 2 ^ 32
def done (price p : Nat) : Bool := price ≤ p
/-- The exit condition holds after at most `n` more rounds. -/
def stops (price : Nat) : Nat → Nat → Bool
  | 0, s => done price s
  | n + 1, s => done price s || stops price n (step s)
/-- The state at the first round where it holds, `n` rounds at most. -/
def final (price : Nat) : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => if done price s then s else final price n (step s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [p, c], [] => stops c.toNat 3 p.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [p, c], [] => o.ret.toNat == final c.toNat 3 p.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end ctl_coins
