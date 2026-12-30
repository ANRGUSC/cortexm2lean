import CortexM.Prove.Refute
import CortexM.Prove.Exec
/-!
A long run on one input, in pieces that the kernel evaluates one by one. Between two pieces the state is written out: numbers for the
registers, the flags and ITSTATE, and a list of the bytes written so far, one entry per address. So neither memory nor time of a piece
depends on the steps before it.

Only registers, PC, flags, Q, ITSTATE and RAM are written out. That the rest of the state (mode, masks, exclusive monitor, device reads
and trace) stays as at entry is proved once for all instructions but those that `plain` excludes, for a machine without device regions
that runs in Thread mode. A run that meets another instruction is not refuted this way.
-/
namespace CortexM.Prove
open CortexM.Machine CC2Lean

/-! ### What an instruction leaves alone -/

/-- Instructions that can change neither system registers nor the exclusive monitor. -/
def plain : Instr → Bool
  | .ldrex .. | .strex .. | .clrex | .cps .. | .msr .. => false
  | _ => true

/-- No device region. -/
def noDev : List Region → Bool
  | [] => true
  | g :: gs => (match g.kind with | .dev => false | _ => true) && noDev gs

theorem kindIn_noDev : ∀ {gs : List Region} {a : Word} {n : Nat}, noDev gs = true → kindIn gs a n ≠ some .dev
  | [], _, _, _ => by simp [kindIn]
  | g :: gs, a, n, h => by
    simp only [noDev, Bool.and_eq_true] at h
    unfold kindIn
    split
    · intro e; injection e with e; rw [e] at h; exact absurd h.1 (by decide)
    · exact kindIn_noDev h.2

/-- The bytes an instruction may write: start and length. -/
def wrRange (i : Instr) (s : State) : Option (Word × Nat) :=
  match i with
  | .str sz _ a => some (a.ea s, sz.bytes)
  | .strd _ _ a => some (a.ea s, 8)
  | .stm rn _ db rs => some (if db then s.r rn - BitVec.ofNat 32 (4 * rs.length) else s.r rn, 4 * rs.length)
  | _ => none
def outside (o : Option (Word × Nat)) (x : Word) : Prop := match o with | none => True | some (a, n) => n ≤ (x - a).toNat

/-- `t` differs from `s` at most in registers, PC, flags, Q, ITSTATE and the bytes of memory outside `W`. -/
structure Fr (W : Word → Prop) (s t : State) : Prop where
  sys : t.sys = s.sys
  excl : t.excl = s.excl
  dev : t.dev = s.dev
  reads : t.reads = s.reads
  trace : t.trace = s.trace
  mem : ∀ x, W x → t.mem x = s.mem x

theorem Fr.trans {W s t u} (h : Fr W s t) (h' : Fr W t u) : Fr W s u :=
  ⟨h'.sys.trans h.sys, h'.excl.trans h.excl, h'.dev.trans h.dev, h'.reads.trans h.reads, h'.trace.trans h.trace,
   fun x hx => (h'.mem x hx).trans (h.mem x hx)⟩
theorem Fr.mono {W W' : Word → Prop} {s t} (h : Fr W s t) (hw : ∀ x, W' x → W x) : Fr W' s t :=
  ⟨h.sys, h.excl, h.dev, h.reads, h.trace, fun x hx => h.mem x (hw x hx)⟩

theorem load_keep {cfg : Config} {s t : State} {st : Bool} {sz : Size} {a v : Word} (hd : noDev cfg.regions = true)
    (h : s.load cfg st sz a = .ok (v, t)) : t = s := by
  have hk := kindIn_noDev (a := a) (n := sz.bytes) hd
  unfold State.load at h
  unfold Config.kindAt at h
  split at h
  · cases h
  · split at h
    · injection h with h; injection h with _ h; exact h.symm
    · injection h with h; injection h with _ h; exact h.symm
    · rename_i e; exact absurd e hk
    · cases h

theorem store_keep {cfg : Config} {s t : State} {st : Bool} {sz : Size} {a v : Word} (hd : noDev cfg.regions = true)
    (h : s.store cfg st sz a v = .ok t) : t = { s with mem := Mem.write s.mem sz a v } := by
  have hk := kindIn_noDev (a := a) (n := sz.bytes) hd
  unfold State.store at h
  unfold Config.kindAt at h
  split at h
  · cases h
  · split at h
    · injection h with h; exact h.symm
    · rename_i e; exact absurd e hk
    · cases h

theorem store_fr {cfg : Config} {s t : State} {st : Bool} {sz : Size} {a v : Word} (hd : noDev cfg.regions = true)
    (h : s.store cfg st sz a v = .ok t) : Fr (fun x => sz.bytes ≤ (x - a).toNat) s t := by
  rw [store_keep hd h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun x hx => write_frame _ _ _ _ _ hx⟩

theorem loadRegs_fr {cfg : Config} (hd : noDev cfg.regions = true) {W : Word → Prop} :
    ∀ {rs : List Reg} {s t : State} {a : Word}, s.loadRegs cfg a rs = .ok t → Fr W s t
  | [], s, t, a, h => by injection h with h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | i :: rs, s, t, a, h => by
    unfold State.loadRegs at h
    split at h
    · cases h
    · rename_i v u hu
      have e := load_keep hd hu; subst e
      refine Fr.trans ?_ (loadRegs_fr hd h)
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem storeWords_fr {cfg : Config} (hd : noDev cfg.regions = true) :
    ∀ {vs : List Word} {s t : State} {a : Word}, s.storeWords cfg a vs = .ok t → Fr (fun x => 4 * vs.length ≤ (x - a).toNat) s t
  | [], s, t, a, h => by injection h with h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | v :: vs, s, t, a, h => by
    unfold State.storeWords at h
    split at h
    · cases h
    · rename_i u hu
      refine Fr.trans ((store_fr hd hu).mono fun x hx => ?_) ((storeWords_fr hd h).mono fun x hx => ?_)
      · simp only [List.length_cons, Size.bytes] at hx ⊢; omega
      · have e4 : (4 : Word).toNat = 4 := rfl
        simp only [List.length_cons, BitVec.toNat_sub, BitVec.toNat_add, e4] at hx ⊢
        have := x.isLt; have := a.isLt; omega

theorem wb_fr {W : Word → Prop} (a : Addr) (s t : State) : Fr W t (a.wb s t) := by
  cases a <;> exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem bxTo_fr {W : Word → Prop} {cfg : Config} {v : Word} {s t : State} (h0 : s.sys.ipsr = 0) (h : bxTo cfg v s = .next t) : Fr W s t := by
  unfold bxTo at h
  split at h
  · rename_i e; exact absurd h0 e.1
  · split at h
    · injection h with h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    · cases h

theorem Fr.ipsr {W s t} (h : Fr W s t) (h0 : s.sys.ipsr = 0) : t.sys.ipsr = 0 := by rw [h.sys]; exact h0

/-- A plain instruction in Thread mode on a machine without devices changes no byte outside its range and nothing of the state
that is not written out. -/
theorem exec_fr {cfg : Config} {i : Instr} {len : Word} {s t : State} (hd : noDev cfg.regions = true) (h0 : s.sys.ipsr = 0)
    (hp : plain i = true) (h : exec cfg i len s = .next t) : Fr (outside (wrRange i s)) s t := by
  have triv : ∀ {u : State}, Fr (outside (wrRange i s)) u u := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  cases i <;> simp only [exec, State.adv, wrRange] at h ⊢
  case ldrex => cases hp
  case strex => cases hp
  case clrex => cases hp
  case cps => cases hp
  case msr => cases hp
  case ldr sz sg rt a =>
    split at h; · cases h
    rename_i v u hu
    have e := load_keep hd hu; subst e
    split at h
    · split at h
      · exact (wb_fr a u u).trans (bxTo_fr ((wb_fr (W := fun _ => True) a u u).ipsr h0) h)
      · cases h
    · injection h with h; subst h
      exact (wb_fr a u u).trans ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  case str sz rt a =>
    split at h; · cases h
    rename_i u hu
    injection h with h; subst h
    exact ((store_fr hd hu).trans (wb_fr a s u)).trans ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  case ldrd rt rt2 a =>
    split at h; · cases h
    split at h; · cases h
    rename_i u hu
    injection h with h; subst h
    exact ((loadRegs_fr hd hu).trans (wb_fr a s u)).trans ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  case strd rt rt2 a =>
    split at h; · cases h
    rename_i u hu
    injection h with h; subst h
    exact (((storeWords_fr hd hu).mono fun x hx => hx).trans (wb_fr a s u)).trans ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  case ldm rn wb db rs pc =>
    split at h; · cases h
    rename_i u hu
    have f1 : Fr (fun _ => True) s u := loadRegs_fr hd hu
    have f2 : ∀ (b : Bool) (x : Word), Fr (fun _ => True) u (if b = true then u.setR rn x else u) := by
      intro b x; cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    have f3 := fun b x => f1.trans (f2 b x)
    split at h
    · split at h; · cases h
      rename_i v w hw
      have e := load_keep hd hw; subst e
      exact ((f3 _ _).mono fun _ _ => trivial).trans (bxTo_fr ((f3 _ _).ipsr h0) h)
    · injection h with h; subst h
      exact ((f3 _ _).mono fun _ _ => trivial).trans ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  case stm rn wb db rs =>
    split at h; · cases h
    rename_i u hu
    injection h with h; subst h
    have f1 := storeWords_fr hd hu
    rw [List.length_map] at f1
    cases wb <;> cases db <;> exact f1.trans ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  case bx rm => exact bxTo_fr h0 h
  case tb half rn rm =>
    split at h; · cases h
    rename_i v u hu
    have e := load_keep hd hu; subst e
    injection h with h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  all_goals first
    | (cases h; done)
    | (injection h with h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩)
    | ((repeat' split at h) <;> first
      | (cases h; done)
      | (injection h with h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩))

theorem plain_noFlags (i : Instr) : plain i.noFlags = plain i := by cases i <;> rfl
theorem ea_it (a : Addr) (s : State) (x : BitVec 8) : a.ea { s with it := x } = a.ea s := by cases a <;> rfl
theorem wrRange_it (i : Instr) (s : State) (x : BitVec 8) : wrRange i { s with it := x } = wrRange i s := by
  cases i <;> first | rfl | simp only [wrRange, ea_it]
theorem wrRange_noFlags (i : Instr) (s : State) : wrRange i.noFlags s = wrRange i s := by cases i <;> rfl

/-- The same for an instruction inside or outside an IT block. -/
theorem issue_fr {cfg : Config} {i : Instr} {len : Word} {s t : State} (hd : noDev cfg.regions = true) (h0 : s.sys.ipsr = 0)
    (hp : plain i = true) (h : issue cfg i len s = .next t) : Fr (outside (wrRange i s)) s t := by
  unfold issue at h
  split at h
  · exact exec_fr hd h0 hp h
  · unfold execIt at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · have step : Fr (outside (wrRange i s)) s { s with it := itAdvance s.it } := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
        refine step.trans ?_
        split at h
        · have := exec_fr hd (s := { s with it := itAdvance s.it }) h0 (by rw [plain_noFlags]; exact hp) h
          rw [wrRange_noFlags, wrRange_it] at this; exact this
        · have := exec_fr hd (s := { s with it := itAdvance s.it }) h0 hp h
          rw [wrRange_it] at this; exact this
      · injection h with h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-! ### Values that the kernel evaluates before it goes on -/
def force {α} (n : Nat) (k : Nat → α) : α := match n with | 0 => k 0 | m + 1 => k (Nat.succ m)
theorem force_eq {α} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl
def forceB {α} (b : Bool) (k : Bool → α) : α := match b with | true => k true | false => k false
theorem forceB_eq {α} (b : Bool) (k : Bool → α) : forceB b k = k b := by cases b <;> rfl
def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, k + 1 => nth l k
/-- The first `n` registers in front of `acc`. -/
def collect {α} (r : Reg → Word) : Nat → List Nat → (List Nat → α) → α
  | 0, acc, k => k acc
  | n + 1, acc, k => force (r (Fin.ofNat 16 n)).toNat fun v => collect r n (v :: acc) k
theorem collect_eq {α} (r : Reg → Word) : ∀ n acc, ∃ l, (∀ k : List Nat → α, collect r n acc k = k l) ∧
    (∀ i, i < n → nth l i = (r (Fin.ofNat 16 i)).toNat) ∧ ∀ i, nth l (n + i) = nth acc i
  | 0, acc => ⟨acc, fun _ => rfl, by omega, fun i => by rw [Nat.zero_add]⟩
  | n + 1, acc => by
    obtain ⟨l, h1, h2, h3⟩ := collect_eq (α := α) r n ((r (Fin.ofNat 16 n)).toNat :: acc)
    refine ⟨l, fun k => by rw [collect, force_eq, h1], fun i hi => ?_, fun i => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h2 i h
      · exact h3 0
    · rw [show n + 1 + i = n + (i + 1) by omega, h3]; rfl
theorem collect_all {α} (r : Reg → Word) : ∃ l, (∀ k : List Nat → α, collect r 16 [] k = k l) ∧
    (fun i : Reg => BitVec.ofNat 32 (nth l i.val)) = r := by
  obtain ⟨l, h1, h2, _⟩ := collect_eq (α := α) r 16 []
  refine ⟨l, h1, ?_⟩
  funext i
  rw [h2 i.val i.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  congr 1; ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]

/-- The bytes written so far in blocks of 64 addresses, each address once. -/
abbrev Written := List (Nat × List (Nat × Nat))

/-- A state written out: registers, PC, flags, Q, ITSTATE, and the bytes written so far. -/
structure CS where
  r : List Nat
  pc : Nat
  f : Flags
  q : Bool
  it : Nat
  w : Written

/-- For evaluation. The kernel unfolds the recursors in `find` faster. -/
def findFast {α β} : List (Nat × α) → Nat → β → (α → β) → β
  | [], _, d, _ => d
  | (a, v) :: l, x, d, f => if a = x then f v else findFast l x d f
@[implemented_by findFast] def find {α β} (l : List (Nat × α)) (x : Nat) (d : β) (f : α → β) : β :=
  List.rec (motive := fun _ => β) d (fun p _ ih => Bool.rec (motive := fun _ => β) ih (f p.2) (Nat.beq p.1 x)) l
theorem find_cons {α β} (a : Nat) (v : α) (l x) (d : β) (f) : find ((a, v) :: l) x d f = if a = x then f v else find l x d f := by
  have e : find ((a, v) :: l) x d f = Bool.rec (motive := fun _ => β) (find l x d f) (f v) (Nat.beq a x) := rfl
  rw [e]
  by_cases h : a = x
  · subst h; rw [ite_eq_left rfl, Nat.beq_refl]
  · rw [ite_eq_right h, show Nat.beq a x = false by rw [Bool.eq_false_iff]; intro h'; exact h (Nat.eq_of_beq_eq_true h')]
theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff]; intro h'; exact h (Nat.eq_of_beq_eq_true h')
def look (w : Written) (x : Nat) (d : Byte) : Byte := find w (x / 64) d fun l => find l x d (BitVec.ofNat 8)
/-- `l` with the value `v` for `a`, in place of an older one. -/
def putB {α} (a v : Nat) : List (Nat × Nat) → (List (Nat × Nat) → α) → α
  | [], k => k [(a, v)]
  | (b, y) :: l, k => match Nat.beq b a with | true => k ((a, v) :: l) | false => putB a v l fun l => k ((b, y) :: l)
theorem putB_eq {α} (a v : Nat) : ∀ l : List (Nat × Nat), ∃ l', (∀ k : List (Nat × Nat) → α, putB a v l k = k l') ∧
    ∀ x (d : Byte), find l' x d (BitVec.ofNat 8) = if a = x then BitVec.ofNat 8 v else find l x d (BitVec.ofNat 8)
  | [] => ⟨_, fun _ => rfl, fun x d => by simp only [find_cons]⟩
  | (b, y) :: l => by
    unfold putB
    by_cases h : b = a
    · refine ⟨(a, v) :: l, fun k => by rw [h, Nat.beq_refl], fun x d => ?_⟩
      simp only [find_cons, h]
      by_cases e : a = x
      · rw [ite_eq_left e, ite_eq_left e]
      · rw [ite_eq_right e, ite_eq_right e, ite_eq_right e]
    · obtain ⟨l', h1, h2⟩ := putB_eq (α := α) a v l
      refine ⟨(b, y) :: l', fun k => by rw [beq_false h]; exact h1 _, fun x d => ?_⟩
      simp only [find_cons, h2]
      by_cases e : b = x
      · rw [ite_eq_left e, ite_eq_left e, ite_eq_right (by intro e'; subst e'; exact h e)]
      · rw [ite_eq_right e, ite_eq_right e]
/-- `w` with the byte `v` at `a`, where `p` is the block of `a`. -/
def addB {α} (a v : Nat) (p : Nat) : Written → (Written → α) → α
  | [], k => k [(p, [(a, v)])]
  | (q, l) :: w, k => match Nat.beq q p with | true => putB a v l fun l => k ((q, l) :: w) | false => addB a v p w fun w => k ((q, l) :: w)
theorem addB_eq {α} (a v : Nat) : ∀ w : Written, ∃ w', (∀ k : Written → α, addB a v (a / 64) w k = k w') ∧
    ∀ x d, look w' x d = if a = x then BitVec.ofNat 8 v else look w x d
  | [] => ⟨_, fun _ => rfl, fun x d => by
      simp only [look, find_cons]
      by_cases h : a = x
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right h]; split <;> rfl⟩
  | (q, l) :: w => by
    unfold addB
    by_cases h : q = a / 64
    · obtain ⟨l', h1, h2⟩ := putB_eq (α := α) a v l
      refine ⟨(q, l') :: w, fun k => by rw [h, Nat.beq_refl]; exact h1 _, fun x d => ?_⟩
      simp only [look, find_cons, h2]
      by_cases e : a = x
      · subst e; simp [h]
      · rw [ite_eq_right e]
        split <;> rfl
    · obtain ⟨w', h1, h2⟩ := addB_eq (α := α) a v w
      refine ⟨(q, l) :: w', fun k => ?_, fun x d => ?_⟩
      · rw [beq_false h]; exact h1 _
      · have := h2 x d
        simp only [look, find_cons] at this ⊢
        by_cases e : q = x / 64
        · rw [ite_eq_left e, ite_eq_left e, ite_eq_right (by intro e'; subst e'; exact h e)]
        · rw [ite_eq_right e, ite_eq_right e]; exact this

/-- The state that `c` stands for. All that is not written out is as in `s0`. -/
def CS.st (s0 : State) (c : CS) : State :=
  { s0 with r := fun i => BitVec.ofNat 32 (nth c.r i.val), pc := BitVec.ofNat 32 c.pc, f := c.f, q := c.q, it := BitVec.ofNat 8 c.it,
            mem := fun x => look c.w x.toNat (s0.mem x) }

/-- `w` with the `n` bytes from `a` on. -/
def bytesOf {α} (m : Mem) (a : Nat) : Nat → Written → (Written → α) → α
  | 0, w, k => k w
  | n + 1, w, k => force ((a + n) % 2 ^ 32) fun x => force (m (BitVec.ofNat 32 x)).toNat fun v => force (x / 64) fun p =>
    addB x v p w fun w => bytesOf m a n w k
theorem bytesOf_eq {α} (m : Mem) (a : Nat) : ∀ n w, ∃ w', (∀ k : Written → α, bytesOf m a n w k = k w') ∧
    ∀ (x : Word) d, look w' x.toNat d = if (x - BitVec.ofNat 32 a).toNat < n then m x else look w x.toNat d
  | 0, w => ⟨w, fun _ => rfl, fun x d => by simp⟩
  | n + 1, w => by
    obtain ⟨w1, g1, g2⟩ := addB_eq (α := α) ((a + n) % 2 ^ 32) (m (BitVec.ofNat 32 ((a + n) % 2 ^ 32))).toNat w
    obtain ⟨w', h1, h2⟩ := bytesOf_eq (α := α) m a n w1
    refine ⟨w', fun k => by rw [bytesOf, force_eq, force_eq, force_eq, g1, h1], fun x d => ?_⟩
    rw [h2, g2]
    have hx := x.isLt
    have hs : (x - BitVec.ofNat 32 a).toNat = (2 ^ 32 - a % 2 ^ 32 + x.toNat) % 2 ^ 32 := by simp [BitVec.toNat_sub]
    by_cases h : (x - BitVec.ofNat 32 a).toNat < n
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h]
      by_cases e : (a + n) % 2 ^ 32 = x.toNat
      · rw [ite_eq_left e, e]
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rw [ite_eq_left (by omega)]
      · rw [ite_eq_right e, ite_eq_right (by omega)]

/-! ### One step and a piece of the run -/

/-- The instructions of a run with their sizes, decoded once. -/
abbrev Code := List (Nat × Instr × Word)
def Decoded (cfg : Config) : Code → Prop
  | [] => True
  | (p, il) :: l => instrAt cfg (BitVec.ofNat 32 p) = some il ∧ Decoded cfg l
def getI (T : Code) (x : Nat) : Option (Instr × Word) := find T x none some
theorem getI_eq {cfg} : ∀ {T : Code} {p il}, Decoded cfg T → getI T p = some il → instrAt cfg (BitVec.ofNat 32 p) = some il
  | [], _, _, _, h => by cases h
  | (q, j) :: l, p, i, hT, h => by
    unfold getI at h; rw [find_cons] at h; split at h
    · rename_i e; cases h; rw [← e]; exact hT.1
    · exact getI_eq hT.2 h

/-- One step with a given instruction from a state that is written out to the next one, or `bad`. -/
def nextI {α} (il : Instr × Word) (cfg : Config) (s0 : State) (c : CS) (bad : α) (k : CS → α) : α :=
  match plain il.1 with
  | false => bad
  | true => match issue cfg il.1 il.2 (c.st s0) with
    | .next t =>
      collect t.r 16 [] fun l => force t.pc.toNat fun p => forceB t.f.n fun n => forceB t.f.z fun z => forceB t.f.c fun cc => forceB t.f.v fun v =>
        forceB t.q fun q => force t.it.toNat fun it =>
        match wrRange il.1 (c.st s0) with
        | none => k ⟨l, p, ⟨n, z, cc, v⟩, q, it, c.w⟩
        | some (a, len) => force a.toNat fun a => bytesOf t.mem a len c.w fun w => k ⟨l, p, ⟨n, z, cc, v⟩, q, it, w⟩
    | _ => bad
def nextC {α} (T : Code) (cfg : Config) (s0 : State) (c : CS) (bad : α) (k : CS → α) : α :=
  match getI T c.pc with
  | none => bad
  | some il => nextI il cfg s0 c bad k

theorem state_ext {s t : State} (h1 : s.r = t.r) (h2 : s.pc = t.pc) (h3 : s.f = t.f) (h4 : s.q = t.q) (h5 : s.it = t.it) (h6 : s.mem = t.mem)
    (h7 : s.sys = t.sys) (h8 : s.excl = t.excl) (h9 : s.dev = t.dev) (h10 : s.reads = t.reads) (h11 : s.trace = t.trace) : s = t := by
  cases s; cases t; simp only [State.mk.injEq]; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem nextI_eq {α} {il : Instr × Word} {cfg : Config} {s0 : State} {c : CS} {bad : α} (hd : noDev cfg.regions = true) (h0 : s0.sys.ipsr = 0) :
    (∀ k : CS → α, nextI il cfg s0 c bad k = bad) ∨
      ∃ c', (∀ k : CS → α, nextI il cfg s0 c bad k = k c') ∧ issue cfg il.1 il.2 (c.st s0) = .next (c'.st s0) ∧ c'.pc < 2 ^ 32 := by
  unfold nextI
  cases hp : plain il.1 with
  | false => exact .inl fun _ => rfl
  | true =>
    dsimp only
    cases he : issue cfg il.1 il.2 (c.st s0) with
    | next t =>
      dsimp only
      right
      obtain ⟨l, h1, hr⟩ := collect_all (α := α) t.r
      have hf := issue_fr hd (s := c.st s0) h0 hp he
      have fin (w' : Written) (h : ∀ x, look w' x.toNat (s0.mem x) = t.mem x) :
          (CS.mk l t.pc.toNat ⟨t.f.n, t.f.z, t.f.c, t.f.v⟩ t.q t.it.toNat w').st s0 = t :=
        state_ext hr (by simp [CS.st]) rfl rfl (by simp [CS.st]) (funext h) hf.sys.symm hf.excl.symm hf.dev.symm hf.reads.symm hf.trace.symm
      cases hw : wrRange il.1 (c.st s0) with
      | none =>
        refine ⟨⟨l, t.pc.toNat, ⟨t.f.n, t.f.z, t.f.c, t.f.v⟩, t.q, t.it.toNat, c.w⟩, fun k => by rw [h1]; simp only [force_eq, forceB_eq], ?_⟩
        refine ⟨?_, t.pc.isLt⟩
        rw [fin]; intro x; rw [hf.mem x (by rw [hw]; trivial)]; rfl
      | some p =>
        obtain ⟨a, n⟩ := p
        obtain ⟨w', g1, g2⟩ := bytesOf_eq (α := α) t.mem a.toNat n c.w
        refine ⟨⟨l, t.pc.toNat, ⟨t.f.n, t.f.z, t.f.c, t.f.v⟩, t.q, t.it.toNat, w'⟩, fun k => by rw [h1]; simp only [force_eq, forceB_eq, g1], ?_⟩
        refine ⟨?_, t.pc.isLt⟩
        rw [fin]; intro x; rw [g2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        split
        · rfl
        · rw [hf.mem x (by rw [hw]; simp only [outside]; omega)]; rfl
    | _ => exact .inl fun _ => rfl

theorem nextC_eq {α} {T : Code} {cfg : Config} {s0 : State} {c : CS} {bad : α} (hT : Decoded cfg T) (hd : noDev cfg.regions = true)
    (h0 : s0.sys.ipsr = 0) :
    (∀ k : CS → α, nextC T cfg s0 c bad k = bad) ∨
      ∃ c', (∀ k : CS → α, nextC T cfg s0 c bad k = k c') ∧ step cfg (c.st s0) = .next (c'.st s0) ∧ c'.pc < 2 ^ 32 := by
  unfold nextC
  cases hi : getI T c.pc with
  | none => exact .inl fun _ => rfl
  | some il =>
    dsimp only
    have hst : step cfg (c.st s0) = issue cfg il.1 il.2 (c.st s0) := step_eq_issue (s := c.st s0) (getI_eq hT hi)
    rw [hst]
    exact nextI_eq hd h0

/-- `n` steps, none of them from `stop`. -/
def runC (T : Code) (cfg : Config) (s0 : State) (stop : Nat) : Nat → CS → (CS → Bool) → Bool
  | 0, c, k => k c
  | n + 1, c, k => match Nat.beq c.pc stop with
    | true => false
    | false => nextC T cfg s0 c false fun c' => runC T cfg s0 stop n c' k

theorem runC_eq {T cfg s0} {stop : Word} (hT : Decoded cfg T) (hd : noDev cfg.regions = true) (h0 : s0.sys.ipsr = 0) :
    ∀ {n c k}, c.pc < 2 ^ 32 → runC T cfg s0 stop.toNat n c k = true →
      ∃ c', c'.pc < 2 ^ 32 ∧ k c' = true ∧ ∀ m, run cfg stop (n + m) (c.st s0) = run cfg stop m (c'.st s0)
  | 0, c, k, hp, h => ⟨c, hp, h, fun m => by rw [Nat.zero_add]⟩
  | n + 1, c, k, hp, h => by
    unfold runC at h
    split at h
    · cases h
    · rename_i hb
      have hne : (c.st s0).pc ≠ stop := by
        intro e
        have : (BitVec.ofNat 32 c.pc).toNat = stop.toNat := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp] at this
        rw [this, Nat.beq_refl] at hb; cases hb
      rcases nextC_eq (s0 := s0) (c := c) (bad := false) hT hd h0 with hb | ⟨c', h1, h2, hp'⟩
      · rw [hb] at h; cases h
      · rw [h1] at h
        obtain ⟨d, h3, h4, h5⟩ := runC_eq hT hd h0 hp' h
        refine ⟨d, h3, h4, fun m => ?_⟩
        rw [show n + 1 + m = (n + m) + 1 by omega, run_step hne h2, h5]

def sameNats : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: m => match Nat.beq a b with | true => sameNats l m | false => false
  | _, _ => false
theorem sameNats_eq : ∀ {l m}, sameNats l m = true → l = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    unfold sameNats at h; split at h
    · rename_i e; rw [Nat.eq_of_beq_eq_true e, sameNats_eq h]
    · cases h
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
def samePairs : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (a, x) :: l, (b, y) :: m => match Nat.beq a b with
    | true => match Nat.beq x y with | true => samePairs l m | false => false
    | false => false
  | _, _ => false
theorem samePairs_eq : ∀ {l m}, samePairs l m = true → l = m
  | [], [], _ => rfl
  | (a, x) :: l, (b, y) :: m, h => by
    unfold samePairs at h; split at h
    · rename_i e; split at h
      · rename_i e'; rw [Nat.eq_of_beq_eq_true e, Nat.eq_of_beq_eq_true e', samePairs_eq h]
      · cases h
    · cases h
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
def sameW : Written → Written → Bool
  | [], [] => true
  | (a, x) :: l, (b, y) :: m => match Nat.beq a b with
    | true => match samePairs x y with | true => sameW l m | false => false
    | false => false
  | _, _ => false
theorem sameW_eq : ∀ {l m}, sameW l m = true → l = m
  | [], [], _ => rfl
  | (a, x) :: l, (b, y) :: m, h => by
    unfold sameW at h; split at h
    · rename_i e; split at h
      · rename_i e'; rw [Nat.eq_of_beq_eq_true e, samePairs_eq e', sameW_eq h]
      · cases h
    · cases h
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
def CS.same (c d : CS) : Bool := match sameNats c.r d.r with
  | false => false
  | true => match Nat.beq c.pc d.pc with
    | false => false
    | true => match decide (c.f = d.f) with
      | false => false
      | true => match decide (c.q = d.q) with
        | false => false
        | true => match Nat.beq c.it d.it with
          | false => false
          | true => sameW c.w d.w
theorem CS.same_eq {c d : CS} (h : c.same d = true) : c = d := by
  unfold same at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  rename_i h4
  split at h; · cases h
  rename_i h5
  cases c; cases d
  simp only [CS.mk.injEq]
  exact ⟨sameNats_eq h1, Nat.eq_of_beq_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4, Nat.eq_of_beq_eq_true h5, sameW_eq h⟩

/-- The run from `c` reaches `d`. -/
def Reach (cfg : Config) (stop : Word) (s0 : State) (c d : CS) : Prop :=
  ∃ n, ∀ m, run cfg stop (n + m) (c.st s0) = run cfg stop m (d.st s0)
theorem Reach.piece {T cfg stop s0} (hT : Decoded cfg T) (hd : noDev cfg.regions = true) (h0 : Nat.beq s0.sys.ipsr 0 = true) (n : Nat) (c d : CS)
    (hp : Nat.blt c.pc (2 ^ 32) = true) (h : runC T cfg s0 stop.toNat n c (fun x => x.same d) = true) : Reach cfg stop s0 c d := by
  obtain ⟨x, _, h1, h2⟩ := runC_eq hT hd (Nat.eq_of_beq_eq_true h0) (Nat.le_of_ble_eq_true hp) h
  rw [CS.same_eq h1] at h2
  exact ⟨n, h2⟩
theorem Reach.trans {cfg stop s0 c d e} (h : Reach cfg stop s0 c d) (h' : Reach cfg stop s0 d e) : Reach cfg stop s0 c e := by
  obtain ⟨n, h1⟩ := h; obtain ⟨m, h2⟩ := h'
  exact ⟨n + m, fun k => by rw [Nat.add_assoc, h1, h2]⟩

/-- The entry state written out, before anything is stored. -/
def startC (s : State) (c : CS) : Bool :=
  collect s.r 16 [] fun l => force s.pc.toNat fun p => force s.it.toNat fun it => (CS.mk l p s.f s.q it []).same c
theorem startC_eq {s : State} {c : CS} (h : startC s c = true) : c.st s = s := by
  unfold startC at h
  obtain ⟨l, h1, hr⟩ := collect_all (α := Bool) s.r
  rw [h1, force_eq, force_eq] at h
  rw [← CS.same_eq h]
  exact state_ext hr (by simp [CS.st]) rfl rfl (by simp [CS.st]) rfl rfl rfl rfl rfl rfl

theorem refute_pieces {img : Image} {g : Signature} {c : Contract} (i : In) (l : Layout) (a b : CS) (hp : c.pre i = true) (hf : Fits img g i l)
    (hs : startC (plainEntry img g i l) a = true) (hr : Reach (callConfig img g i l) l.ret (plainEntry img g i l) a b)
    (he : BitVec.ofNat 32 b.pc = l.ret) (hb : (!c.post i (outcome g i l (b.st (plainEntry img g i l)))) = true) : ¬ MeetsContract img g c := by
  obtain ⟨n, h⟩ := hr
  refine refute i l n hp hf ?_
  have h1 := h 0
  rw [startC_eq hs, run_stop _ _ _ (show (b.st (plainEntry img g i l)).pc = l.ret from he)] at h1
  unfold badRun; rw [show n = n + 0 from rfl, h1]; exact hb

/-! ### The tactic -/

/-- The states after every `len` steps up to the return address, and the instructions of the run, the most frequent first. -/
partial def pieces (img : Image) (g : Signature) (i : In) (len most : Nat) : Option (List (Nat × CS) × Code) :=
  let l := plainLayout g i
  let s := plainEntry img g i l
  let cfg := callConfig img g i l
  let rec go (c : CS) (n left : Nat) (out : List (Nat × CS)) (T : Std.HashMap Nat ((Instr × Word) × Nat)) : Option (List (Nat × CS) × Code) :=
    if c.pc == l.ret.toNat then some (((n, c) :: out).reverse, (T.toList.mergeSort fun a b => a.2.2 ≥ b.2.2).map fun x => (x.1, x.2.1)) else
    if left == 0 then none else
    let (n, out) := if n == len then (0, (n, c) :: out) else (n, out)
    let il? := match T[c.pc]? with | some (il, k) => some (il, k + 1) | none => (instrAt cfg (BitVec.ofNat 32 c.pc)).map (·, 1)
    match il? with
    | none => none
    | some (il, k) => match nextI il cfg s c none some with
      | some c' => go c' (n + 1) (left - 1) out (T.insert c.pc (il, k))
      | none => none
  collect s.r 16 [] fun r => go ⟨r, s.pc.toNat, s.f, s.q, s.it.toNat, []⟩ 0 most [(0, ⟨r, s.pc.toNat, s.f, s.q, s.it.toNat, []⟩)] {}

open Lean Meta Elab Tactic
instance : ToExpr CS where
  toTypeExpr := mkConst ``CS
  toExpr c := mkAppN (mkConst ``CS.mk) #[toExpr c.r, toExpr c.pc,
    mkAppN (mkConst ``Flags.mk) #[toExpr c.f.n, toExpr c.f.z, toExpr c.f.c, toExpr c.f.v], toExpr c.q, toExpr c.it, toExpr c.w]
unsafe def evalPieces (e : Expr) : MetaM (Option (List (Nat × CS) × Code)) := do evalExpr _ (← inferType e) e
@[implemented_by evalPieces] opaque evalPiecesI (e : Expr) : MetaM (Option (List (Nat × CS) × Code))

/-- Proof of `¬ MeetsContract ..` by a given input: scalars, then the bytes of each region. Every piece of the run is a lemma. -/
elab "refute_contract_with " vs:term:max rs:term:max : tactic => do
  let goal ← getMainGoal
  let_expr Not p := ← instantiateMVars (← goal.getType) | throwError "not a refutation"
  let_expr MeetsContract img g c := p | throwError "not a MeetsContract goal"
  let i ← Term.elabTermEnsuringType (← `((⟨List.map ofNat64 ($vs : List Nat), List.map ofBytes ($rs : List (List Nat))⟩ : In))) (mkConst ``In)
  Term.synthesizeSyntheticMVarsNoPostponing
  let i ← instantiateMVars i
  let l ← mkAppM ``plainLayout #[g, i]
  let entry ← mkAppM ``plainEntry #[img, g, i, l]
  let cfg ← mkAppM ``callConfig #[img, g, i, l]
  let stop ← mkAppM ``Layout.ret #[l]
  let some (ps, T) ← evalPiecesI (← mkAppM ``pieces #[img, g, i, mkNatLit 250, mkNatLit 100000])
    | throwError "the input does not lead to a return within 100000 steps of plain instructions"
  let lemma (p pf : Expr) : MetaM Expr := return mkConst (← mkAuxLemma [] p pf)
  let isTrue (b : Expr) : MetaM Expr := do lemma (← mkEq b (mkConst ``true)) (← mkEqRefl (mkConst ``true))
  -- the table as one term whose tails are shared, so the proof that it is decoded grows with its length only
  let entryTy := toTypeExpr (α := Nat × Instr × Word)
  let mut hT := mkConst ``True.intro
  let mut tl := mkApp (mkConst ``List.nil [0]) entryTy
  for (p, il) in T.reverse do
    let x ← mkAppM ``instrAt #[cfg, ← mkAppM ``BitVec.ofNat #[mkNatLit 32, mkNatLit p]]
    let r := toExpr (some il)
    let h ← lemma (← mkEq x r) (← mkEqRefl r)
    hT := mkApp4 (mkConst ``And.intro) (← mkEq x r) (mkApp2 (mkConst ``Decoded) cfg tl) h hT
    tl := mkApp3 (mkConst ``List.cons [0]) entryTy (toExpr (p, il)) tl
  let tbl ← mkAuxDeclName `code
  addDecl (.defnDecl { name := tbl, levelParams := [], type := mkConst ``Code, value := tl, hints := .abbrev, safety := .safe })
  let hT' ← lemma (← mkAppM ``Decoded #[cfg, mkConst tbl]) hT
  let hd ← isTrue (← mkAppM ``noDev #[← mkAppM ``Config.regions #[cfg]])
  let h0 ← isTrue (← mkAppM ``Nat.beq #[← mkAppM ``Sys.ipsr #[← mkAppM ``State.sys #[entry]], mkNatLit 0])
  let (_, a) :: rest := ps | throwError "no state"
  let some (_, z) := ps.getLast? | throwError "no state"
  let mut prev := toExpr a
  let mut h? : Option Expr := none
  for (n, d) in rest do
    let next := toExpr d
    let k := mkLambda `x .default (mkConst ``CS) (mkApp2 (mkConst ``CS.same) (mkBVar 0) next)
    let h ← isTrue (← mkAppM ``runC #[mkConst tbl, cfg, entry, ← mkAppM ``BitVec.toNat #[stop], mkNatLit n, prev, k])
    let h ← mkAppM ``Reach.piece #[hT', hd, h0, mkNatLit n, prev, next, ← mkEqRefl (mkConst ``true), h]
    h? := some (← match h? with | some h0 => mkAppM ``Reach.trans #[h0, h] | none => pure h)
    prev := next
  let some hr := h? | throwError "no step"
  let first := toExpr a; let last := toExpr z
  let hp ← isTrue (← mkAppM ``Contract.pre #[c, i])
  let fits ← mkAppM ``Fits #[img, g, i, l]
  let hf ← mkDecideProof fits
  let hs ← isTrue (← mkAppM ``startC #[entry, first])
  let he ← mkEqRefl stop
  let out ← mkAppM ``outcome #[g, i, l, ← mkAppM ``CS.st #[entry, last]]
  let hb ← isTrue (← mkAppM ``not #[← mkAppM ``Contract.post #[c, i, out]])
  goal.assign (← mkAppM ``refute_pieces #[i, l, first, last, hp, hf, hs, hr, he, hb])
  replaceMainGoal []

end CortexM.Prove
