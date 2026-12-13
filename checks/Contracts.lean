import RangeH
open RangeH RangeH.Tm

-- No implicit program, confluence, listing, controller or classifier arguments.
example : ∃ f, Closed f ∧ ¬ H (ap f ident) (ap f bot) ∧
    ∀ x, Closed x → H (ap f x) (ap f ident) ∨ H (ap f x) (ap f bot) := by
  obtain ⟨f,d,_⟩ := polonsky
  exact ⟨f,d⟩

example : ∃ f, Closed f ∧ ¬ H (ap f ident) (ap f bot) ∧
    ∀ x, Closed x → (H (ap f x) (ap f ident) ↔ ¬H (ap f x) (ap f bot)) := exactlyTwo

example : ¬ (∀ f, Closed f →
    (∀ x y, Closed x → Closed y → H (ap f x) (ap f y)) ∨
    (∃ xs : Nat → Tm, (∀ i, Closed (xs i)) ∧
      ∀ i j, i ≠ j → ¬H (ap f (xs i)) (ap f (xs j)))) := problem3

example (n : Nat) :
    (∃ f, Closed f ∧ ∃ y : Fin n → Tm,
      (∀ i, ∃ x, Closed x ∧ H (ap f x) (y i)) ∧
      (∀ i j, i ≠ j → ¬H (y i) (y j)) ∧
      (∀ x, Closed x → ∃ i, H (ap f x) (y i))) ↔ 0 < n := finiteSpectrum n

example : Closed ident ∧ ∃ xs : Nat → Tm, (∀ i, Closed (xs i)) ∧
    ∀ i j, i ≠ j → ¬H (ap ident (xs i)) (ap ident (xs j)) := identityInfinite

example : ¬H ident bot := H.neBot
example : ∃ f, Doubleton f ∧
    H (ap f (lam (lam (v 1)))) (ap f ident) ∧
    H (ap f (lam (lam (v 0)))) (ap f bot) ∧
    ¬H (ap f (lam (lam (v 1)))) (ap f (lam (lam (v 0)))) := polonsky

example (x y) : H x y ↔ ∀ R, Sensible R → R x y := correctTheory x y
example (x) : (¬∃ u, BetaStar x u ∧ Hnf u) ↔ ¬Sol x := uns_iff x
example {x y} (e : H x y) (s : Env) : H (sub s x) (sub s y) := e.uniform s
example : ∃ f, ExactRange f 1 := (finiteSpectrum 1).mpr (by decide)
example : ∃ f, ExactRange f 3 := (finiteSpectrum 3).mpr (by decide)
example : ¬∃ f, ExactRange f 0 := fun ⟨f,h⟩ => noEmptyRange f h
example (t : Tm) (n : Nat) (h : Bdd n t) : Sol t ↔
    ∃ xs, (∀ a ∈ xs, Closed a) ∧ Conv (spine (bindAll n t) xs) ident := wadsworth h
