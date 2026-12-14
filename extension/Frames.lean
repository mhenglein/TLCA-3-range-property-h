import extension.Idle

/- Positions in which the argument can be placed without increasing
   depth. A locally bound head stays a variable under all substitutions
   outside the redex. The two extra cases permit self-application or
   application to another such expression, subject to tests on the input. -/
namespace RangeH.Marks.Clock
open Tm Frontier
namespace Rule

inductive Kind where
  | plain
  | self
  | apply
  deriving DecidableEq

/-- The head is bound by one of the n intervening lambdas. -/
inductive Local (n : Nat) : Tm → Prop where
  | var {i} : i < n → Local n (v i)
  | app {f x} : Local n f → Local n (ap f x)

inductive Frame (c : Kind) : Nat → Tm → Prop where
  | idle {n x} : Idle n x → Frame c n x
  | slot (n) : Frame c n (v n)
  | abs {n b} : Frame c (n+1) b → Frame c n (lam b)
  | app {n f x} : Local n f → Frame c n f → Frame c n x → Frame c n (ap f x)
  | copy {n x} : c = .self → Approx x (v n) → Frame c n (ap (v n) x)
  | call {n x} : c = .apply → Frame c n x → Frame c n (ap (v n) x)

variable {c : Kind} {x y f a b : Tm} {n : Nat} {s : Env}

theorem Local.neutral (h : Local n f) : Neutral f := by
  induction h with
  | var => exact .var _
  | app _ i => exact .app i

theorem Local.step (h : Local n f) (p : Par f a) : Local n a := by
  induction h generalizing a with
  | var k => cases p; exact .var k
  | app l i => cases p with
    | ap d => exact .app (i d)
    | beta => cases l

theorem Local.prune (h : Local n f) (l : Approx a f) (s : Sol a) : Local n a := by
  induction h generalizing a with
  | var e => cases l with
    | var => exact .var e
    | erase u => exact (u s).elim
  | app _ i => cases l with
    | app p => exact .app (i p s.left)
    | erase u => exact (u s).elim

theorem Local.subst (h : Local n f) (l : ∀ i, i < n → s i = v i) :
    Local n (sub s f) := by
  induction h with
  | var e => rw [sub,l _ e]; exact .var e
  | app _ i => exact .app i

theorem Frame.step (h : Frame c n x) (p : Par x y) : Frame c n y := by
  induction h generalizing y with
  | idle e => exact .idle (e.step p)
  | slot => cases p; exact .slot _
  | abs _ i => cases p with | lam a => exact .abs (i a)
  | app h _ _ i j =>
    cases p with
    | ap d r => exact .app (h.step d) (i d) (j r)
    | beta => cases h
  | copy e l =>
    cases p with | ap d r =>
    cases d
    obtain ⟨_,q,b⟩ := copyLeft l r
    cases q
    exact .copy e b
  | call e _ i =>
    cases p with | ap d r =>
    cases d
    exact .call e (i r)

theorem Frame.prune (h : Frame c n x) (p : Approx y x) : Frame c n y := by
  by_cases s : Sol y
  · induction h generalizing y with
    | idle e => exact .idle (e.prune p)
    | slot => cases p with
      | var => exact .slot _
      | erase u => exact (u s).elim
    | abs _ i =>
      cases p with
      | abs e =>
        cases s with | under s => exact .abs (i e s)
      | erase u => exact (u s).elim
    | @app n f x a _ _ i j =>
      cases p with
      | erase e => exact (e s).elim
      | @app g _ y _ l r =>
        apply Frame.app (a.prune l s.left) (i l s.left)
        by_cases k : Sol y
        · exact j r k
        exact .idle (.dead k)
    | copy h k =>
      cases p with
      | erase e => exact (e s).elim
      | app l r => cases l with
        | var => exact .copy h (approxTrans r k)
        | erase e => exact (e s.left).elim
    | call h _ i =>
      cases p with
      | erase e => exact (e s).elim
      | @app _ _ y _ l r => cases l with
        | var =>
          apply Frame.call h
          by_cases k : Sol y
          · exact i r k
          exact .idle (.dead k)
        | erase e => exact (e s.left).elim
  exact .idle (.dead s)

theorem Frame.subst (h : Frame c n x) (l : ∀ i, i ≤ n → s i = v i)
    (r : ∀ i, i ≠ n → Idle n (s i)) : Frame c n (sub s x) := by
  induction h generalizing s with
  | idle e => exact .idle (e.subst r)
  | slot => rw [sub,l _ (Nat.le_refl _)]; exact .slot _
  | app h _ _ i j => exact .app (h.subst (fun i k => l i (Nat.le_of_lt k))) (i l r) (j l r)
  | abs _ i =>
    apply Frame.abs
    apply i _ (Idle.upEnv r)
    intro k e
    cases k with
    | zero => rfl
    | succ k => change wk (s k) = _; rw [l _ (Nat.le_of_succ_le_succ e)]; rfl
  | copy h k =>
    have t := k.mapSub (s := s) (r := s) (fun _ => .refl _ _)
    rw [sub,l _ (Nat.le_refl _)] at t
    rw [sub,sub,l _ (Nat.le_refl _)]
    exact .copy h t
  | call h _ i =>
    rw [sub,sub,l _ (Nat.le_refl _)]
    exact .call h (i l r)

theorem Frame.outside (h : Frame c 0 x) (s) : Frame c 0 (sub (up s) x) := by
  apply h.subst
  · intro i k; cases Nat.eq_zero_of_le_zero k; rfl
  intro i k
  cases i with
  | zero => contradiction
  | succ => exact Idle.unused _

end Rule

end RangeH.Marks.Clock
