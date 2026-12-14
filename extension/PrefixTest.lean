import extension.TestStep

/- A single contraction can expose an abstraction at its parent.
   Its leading lambda block is then shorter than that of the binder
   just used, unless substitution extended the block. -/
namespace RangeH.Marks.Clock
open Tm BinderTest

def leading : Tm → Nat
  | lam b => leading b + 1
  | _ => 0

variable {t u b a f x y v : Tm} {s : Env} {d k : Nat} {w : Bool}
  {C : Context} {G : BinderTest} {p : Contraction}

theorem leadingPar (h : Par t u) : leading t ≤ leading u := by
  induction h with
  | lam _ i => exact Nat.succ_le_succ i
  | var | ap | beta => exact Nat.zero_le _

theorem leadingSub (s : Env) (t) : leading t ≤ leading (sub s t) := by
  induction t generalizing s with
  | lam _ i => exact Nat.succ_le_succ (i _)
  | v | ap => exact Nat.zero_le _

theorem leadingLive (h : Approx t u) (l : Sol t) : leading t = leading u := by
  induction h with
  | var | app => rfl
  | erase h => exact (h l).elim
  | abs _ i => cases l with | under l => exact congrArg Nat.succ (i l)

/-- Count the lambdas *after* the first binder. Zero accepts all. -/
def tall (k : Nat) : BinderTest where
  test b := decide (k ≤ leading b)
  step h e := decide_eq_true (Nat.le_trans (of_decide_eq_true e) (leadingPar h))
  subst s e := decide_eq_true (Nat.le_trans (of_decide_eq_true e) (leadingSub (up s) _))

theorem tallEven (k) : (tall k).Even := by
  intro _ _ h l
  simp only [tall,leadingLive h l]

private theorem lifted (h : ∀ i, leading (s i) = 0) : ∀ i, leading (up s i) = 0 := by
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    specialize h i
    change leading (wk (s i)) = 0
    generalize e : s i = x at h ⊢
    cases x <;> simp_all [leading,wk,ren]

theorem leadingFixed (h : ∀ i, leading (s i) = 0) (t) : leading (sub s t) = leading t := by
  induction t generalizing s with
  | v i => exact h i
  | ap => rfl
  | lam _ i => exact congrArg Nat.succ (i (lifted h))

theorem clearShort (h : ∀ i, leading (s i) = 0) (k w t) : (tall k).Clear s w t := by
  induction t generalizing s w with
  | v i =>
    intro _
    specialize h i
    generalize e : s i = x at h ⊢
    cases x <;> simp_all [leading,selects]
  | ap _ _ i j => exact ⟨i h true,j h false⟩
  | lam _ i =>
    refine ⟨fun _ => ?_,i (lifted h) false⟩
    simp only [tall,leadingFixed (lifted h)]

def Context.operator (w : Bool) : Context → Bool
  | .hole => w
  | .abs c | .right _ c => c.operator false
  | .left c _ => c.operator true

/-- Existing operator lambdas above the contraction must keep their
    status. The hole itself may become the operator of an application. -/
def Context.clear (G : BinderTest) (w : Bool) (t u : Tm) : Context → Prop
  | .hole => True
  | .abs c => (w = true → G.test (c.atTerm t) = G.test (c.atTerm u)) ∧ c.clear G false t u
  | .left c _ => c.clear G true t u
  | .right _ c => c.clear G false t u

theorem Context.exact (i : G.Exact (C.operator w) t u) (j : C.clear G w t u) :
    G.Exact w (C.atTerm t) (C.atTerm u) := by
  induction C generalizing w with
  | hole => exact i
  | abs _ h => exact (h (w := false) i j.2).abs j.1
  | left _ _ h => exact (h (w := true) i j).app (.refl _ _ _)
  | right _ _ h => exact Exact.app (.refl _ _ _) (h (w := false) i j)

theorem Context.leading (h : C.operator false = true) (t u) :
    Clock.leading (C.atTerm t) = Clock.leading (C.atTerm u) := by
  induction C with
  | hole => cases h
  | left | right => rfl
  | abs _ ih => exact congrArg Nat.succ (ih h)

theorem Context.keepTall (e : k = 0 ∨ C.operator w = true) (t u) :
    C.clear (tall k) w t u := by
  induction C generalizing w with
  | hole => trivial
  | left _ _ i => exact i (w := true) e
  | right _ _ i => exact i (w := false) e
  | abs c i =>
    refine ⟨?_,i (w := false) e⟩
    intro _
    rcases e with rfl|e
    · simp [tall]
    simp only [tall,c.leading e t u]


theorem Contraction.test (h : G.test p.body = true)
    (l : G.Clear (push p.arg Tm.v) false p.body)
    (k : p.ctx.operator false = true → G.selects (inst p.body p.arg) = false)
    (e : p.ctx.clear G false (ap (lam p.body) p.arg) (inst p.body p.arg)) :
    G.Exact false p.start p.finish :=
  Context.exact (.beta h l k) e

def Contraction.threshold (p : Contraction) :=
  if p.ctx.operator false then leading p.body else 0

/-- When the argument is not an abstraction, choose the threshold at
    the length of the binder block if a new operator can be exposed. -/
theorem Contraction.short (h : leading p.arg = 0) :
    (tall p.threshold).Exact false p.start p.finish := by
  have l : ∀ i, leading (push p.arg Tm.v i) = 0 := by
    intro i
    cases i with
    | zero => exact h
    | succ => rfl
  apply p.test _ (clearShort l _ _ _)
  · intro e
    have z : leading (inst p.body p.arg) = leading p.body := leadingFixed l _
    simp only [threshold,e,if_true]
    generalize inst p.body p.arg = u at z ⊢
    cases u <;> simp_all [leading,tall,selects] <;> omega
  · apply Context.keepTall
    unfold threshold
    split <;> simp_all
  simp [threshold,tall]
  split <;> simp

/-- One single contextual step on either reduction is sufficient
    if its argument is a variable or an application. -/
theorem shortAgreement (h : leading p.arg = 0) (l : Approx x y) (i : Red x u)
    (j : Red y v) (r : Approx v u)
    (e : (x = p.start ∧ u = p.finish) ∨ (y = p.start ∧ v = p.finish)) :
    Sync x y ∧ Sync v u := by
  apply BinderTest.agree (tallEven p.threshold) l i j r
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (p.short h)
  exact .inr (p.short h)

end RangeH.Marks.Clock
