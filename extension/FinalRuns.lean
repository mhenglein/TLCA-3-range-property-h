import extension.ProjectRuns

/- A reduction returning lambdas can be followed at disjoint
   positions by arbitrary, unequal runs of root events. Moreover
   matched events may precede a fresh descent, as may any two
   runs which exhaust all events at the respective roots. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard

namespace Rule

def returns : Rule where
  use b _ := ∃ d, b = lam d
  step := by rintro _ _ _ _ ⟨_,rfl⟩ p _; cases p; exact ⟨_,rfl⟩
  subst := by rintro _ _ ⟨_,rfl⟩ _; exact ⟨_,rfl⟩

theorem returning : returns.Decreasing := by
  rintro _ _ ⟨_,rfl⟩ _ _ _ e
  cases e

variable {x y t u f g a b : Tm}

theorem toApp (p : returns.Path x (ap f a)) :
    ∃ g b, x = ap g b ∧ returns.Path g f ∧ returns.Path b a := by
  cases x with
  | v => cases variableFixed p.red
  | lam =>
    obtain ⟨_,eq,_⟩ := p.under
    cases eq
  | ap =>
    rcases p.split with ⟨_,_,eq,i,j⟩|⟨_,_,_,_,⟨_,rfl⟩,q⟩
    · cases eq; exact ⟨_,_,rfl,i,j⟩
    obtain ⟨_,eq,_⟩ := splitLam q.red
    cases eq

theorem pullTurn (p : returns.Path x t) (r : Turn t u) (e : Turn x y) :
    returns.Path y u := by
  obtain ⟨_,_,rfl⟩ := r.source
  obtain ⟨_,_,rfl,k,j⟩ := toApp p
  obtain ⟨_,v,d⟩ := e.divide (g := returns) ⟨_,_,_,_,rfl,rfl,k,j⟩
  rwa [r.unique v]

theorem toLam (p : returns.Path x (lam a)) (h : ∀ u, ¬ Turn x u) (s : Sol x) :
    ∃ b, x = lam b ∧ returns.Path b a := by
  cases x with
  | v => cases variableFixed p.red
  | lam => exact ⟨_,rfl,p.atLam⟩
  | ap =>
    rcases p.casesApp with ⟨_,_,_,_,_,e,_⟩|e
    · cases e
    cases e.moves s ⟨.nil _,h⟩

end Rule

/-- The first pair of terms supplies the starting points.
    The second pair gives the results of the final runs. -/
inductive FinalRuns : Tm → Tm → Tm → Tm → Prop where
  | endAt {i j t u z w} : Turns i t z → Turns j u w → FinalRuns t u z w
  | both {t u a b z w} : Turn t a → Turn u b → FinalRuns a b z w → FinalRuns t u z w
  | stop {i j t u a b z w} :
      Complete i t a → Complete j u b → FinalRuns a b z w → FinalRuns t u z w
  | abs {t u z w} : FinalRuns t u z w → FinalRuns (lam t) (lam u) (lam z) (lam w)
  | app {t u z w f g a b} : FinalRuns t u z w → FinalRuns f g a b →
      FinalRuns (ap t f) (ap u g) (ap z a) (ap w b)

variable {x y t u z w f g a b : Tm}

theorem FinalRuns.red (p : FinalRuns t u z w) : Red t z ∧ Red u w := by
  induction p with
  | endAt a b => exact ⟨a.red,b.red⟩
  | both a b _ i => exact ⟨a.red.trans i.1,b.red.trans i.2⟩
  | stop a b _ i => exact ⟨a.1.red.trans i.1,b.1.red.trans i.2⟩
  | abs _ i => exact ⟨i.1.lam,i.2.lam⟩
  | app _ _ i j => exact ⟨i.1.ap j.1,i.2.ap j.2⟩

open Rule

private theorem deadRuns (l : ¬ Sol x) (a : FinalRuns t u z w)
    (p : returns.Path x t) (q : returns.Path y u) (r : Approx w z) :
    Sync x y ∧ Sync w z := by
  have e : ¬ Sol z := fun h => l (h.back (p.red.trans a.red.1))
  have v : ¬ Sol w := fun h => e (r.sol h)
  exact ⟨⟨0,.erase l (fun _ h => v (h.fwd (q.red.trans a.red.2)))⟩,
    0,.erase v (fun _ => e)⟩

theorem FinalRuns.agree (d : FinalRuns t u z w) (l : Approx x y)
    (p : returns.Path x t) (q : returns.Path y u) (r : Approx w z) :
    Sync x y ∧ Sync w z := by
  induction d generalizing x y with
  | endAt a b => exact finishRuns l p q a b r returning.bypass returning.bypass
  | both a b d i =>
    by_cases s : Sol x
    · obtain ⟨_,e⟩ := p.liftTurn s a
      obtain ⟨_,k,w,h⟩ := e.matching l s
      obtain ⟨j,t⟩ := i w (pullTurn p a e) (pullTurn q b k) r
      exact ⟨h j,t⟩
    exact deadRuns s (.both a b d) p q r
  | stop a b d i =>
    by_cases s : Sol x
    · obtain ⟨_,_,e⟩ := completeExists s
      obtain ⟨_,k,w,h⟩ := e.matching l s
      obtain ⟨j,t⟩ := i w (p.project s e a) (q.project (l.sol s) k b) r
      exact ⟨h j,t⟩
    exact deadRuns s (.stop a b d) p q r
  | @abs t u z w d i =>
    by_cases s : Sol x
    · have sy := l.sol s
      have sw := (sy.fwd q.red).fwd d.red.2.lam
      obtain ⟨_,_,e⟩ := completeExists s
      obtain ⟨_,k,a,h⟩ := e.matching l s
      have live := s.fwd e.1.red
      have terminal (t) : Complete 0 (lam t) (lam t) := ⟨.nil _,by intro _ e; cases e⟩
      obtain ⟨_,eq,f⟩ := toLam (p.project s e (terminal _)) e.2 live
      obtain ⟨_,eq',g⟩ := toLam (q.project sy k (terminal _)) k.2 (a.sol live)
      subst_vars
      cases a with
      | erase e => exact (e live).elim
      | abs a =>
        cases r with
        | erase e => exact (e sw).elim
        | abs r =>
          obtain ⟨j,t⟩ := i a f g r
          exact ⟨h (j.abs a),t.abs r⟩
    exact deadRuns s (.abs d) p q r
  | app d h i j =>
    by_cases s : Sol x
    · have sw := ((l.sol s).fwd q.red).fwd (d.red.2.ap h.red.2)
      obtain ⟨_,_,rfl,f,a⟩ := toApp p
      obtain ⟨_,_,rfl,g,b⟩ := toApp q
      cases l with
      | erase e => exact (e s).elim
      | app l m =>
        cases r with
        | erase e => exact (e sw).elim
        | app r n =>
          obtain ⟨c,d⟩ := i l f g r
          obtain ⟨e,f⟩ := j m a b n
          exact ⟨c.app l e m,d.app r f n⟩
    exact deadRuns s (.app d h) p q r

end RangeH.Marks.Clock
