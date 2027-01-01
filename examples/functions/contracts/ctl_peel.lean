import CC2Lean
open CC2Lean
namespace ctl_peel
def step (x : Nat) : Nat := x / 2
def done (x : Nat) : Bool := x % 2 == 0
/-- The exit condition holds after at most `n` more rounds. -/
def stops : Nat → Nat → Bool
  | 0, s => done s
  | n + 1, s => done s || stops n (step s)
/-- The state at the first round where it holds, `n` rounds at most. -/
def final : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => if done s then s else final n (step s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => stops 2 x.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => o.ret.toNat == final 2 x.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end ctl_peel
