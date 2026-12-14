import extension.FirstCrossing

/- A local check before substituting the argument. When a permitted
   contraction produces a solvable application, the open call count
   must decrease. The other contractions need no tests. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard
namespace Rule

variable {g h : Rule} {t u f a k b x y z v d w : Tm} {m n : Nat}

def Decreasing (g : Rule) :=
  ∀ ⦃b a⦄, g.use b a → Sol (ap (lam b) a) →
    ∀ ⦃k d⦄, inst b a = ap k d → ∀ n, Calls n (ap k d) → Calls (n+1) (ap (lam b) a)

theorem CallsShorter {t} (h : Calls (n+1) t) : Calls n t := by
  induction n generalizing t with
  | zero => exact .zero _
  | succ n i =>
    cases h with | more p d k =>
    exact .more p d (i k)

private theorem appSource (p : Red t (ap k d)) : ∃ f a, t = ap f a := by
  cases t with
  | v => cases variableFixed p
  | lam =>
    obtain ⟨_,e,_⟩ := splitLam p
    cases e
  | ap => exact ⟨_,_,rfl⟩

private theorem Path.pull (p : g.Path t (ap k d)) (r : g.Decreasing) (s : Sol t)
    (h : Calls n (ap k d)) : Calls n t := by
  obtain ⟨m,e⟩ := s.toN
  induction m using Nat.strongRecOn generalizing t with
  | ind m i =>
    obtain ⟨_,_,rfl⟩ := appSource p.red
    rcases p.split with ⟨_,_,eq,w,z⟩|⟨_,_,w,z,c,l⟩
    · cases eq
      exact (Calls.parts w.red z.red).mpr h
    have a := w.red.ap z.red
    have v := s.fwd a
    obtain ⟨_,_,e⟩ := e.red a
    cases e with | app e =>
    cases e with | pop e =>
    have j := i _ (by omega) l (v.fwd (.beta _ _)) e
    obtain ⟨_,_,eq⟩ := appSource l.red
    rw [eq] at j
    exact (Calls.parts w.red z.red).mpr (CallsShorter (r c v eq _ j))

theorem Crosses.drop (p : g.Crosses t (ap k d)) (r : g.Decreasing)
    (s : Sol t) (h : Calls n (ap k d)) : Calls (n+1) t := by
  obtain ⟨_,_,_,_,rfl,w,z,c,l⟩ := p
  have v := s.fwd (w.red.ap z.red)
  have j := l.pull r (v.fwd (.beta _ _)) h
  obtain ⟨_,_,eq⟩ := appSource l.red
  rw [eq] at j
  exact (Calls.parts w.red z.red).mpr (r c v eq _ j)

theorem Crosses.incomparable (p : g.Crosses t u) (r : g.Decreasing)
    (s : Sol t) : ¬ (Parts t u ∨ Parts u t) := by
  intro e
  have a := s.fwd p.path.red
  obtain ⟨n,h,j⟩ := Calls.last a
  have same : Calls (n+1) t ↔ Calls (n+1) u :=
    e.elim (fun l => Calls.ordered l s) (fun l => (Calls.ordered l a).symm)
  apply j
  apply same.mp
  rcases e with ⟨_,_,_,_,_,rfl,_⟩|⟨_,_,_,_,rfl,_⟩ <;> exact p.drop r s h

theorem falling (l : Approx x y) (p : g.Path x u) (q : h.Path y v) (r : Approx v u)
    (a : g.Decreasing) (b : h.Decreasing) : Sync x y ∧ Sync v u :=
  noCrossing l p q r (fun _ _ _ _ s w e => w.incomparable a s (.inl e))
    (fun _ _ _ _ s w e => w.incomparable b s (.inr e))

end Rule

end RangeH.Marks.Clock
