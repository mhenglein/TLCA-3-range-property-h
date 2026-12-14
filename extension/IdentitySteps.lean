import extension.CopyUp

/- A solvable crossing that compares its two applications
   componentwise may still be harmless. If the operator can
   become I, drop the application and follow its argument. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard
namespace Rule

variable {g h : Rule} {t u a b f k x y z d w : Tm}

def Bypass (g : Rule) :=
  ∀ ⦃f a k b⦄, Sol (ap f a) → g.Crosses (ap f a) (ap k b) →
    (Parts (ap f a) (ap k b) ∨ Parts (ap k b) (ap f a)) →
    g.Path f ident ∧ g.Path a (ap k b) ∧ g.Up ∧ g.Down ∧ g.use (v 0) b

theorem Decreasing.bypass (e : g.Decreasing) : g.Bypass :=
  fun _ _ _ _ s p w => (p.incomparable e s w).elim

/-- A body that is a lambda or the bound variable. -/
inductive Direct : Tm → Prop where
  | abs (t : Tm) : Direct (lam t)
  | id : Direct (v 0)

def direct : Rule where
  use b _ := Direct b
  step := by
    intro _ _ _ _ h p _
    cases h with
    | id => cases p; exact .id
    | abs => cases p; exact .abs _
  subst := by
    intro _ _ h _
    cases h with
    | id => exact .id
    | abs => exact .abs _

theorem directUp : direct.Up := by
  intro b d x y i _ s h
  have a : Sol b := by cases s.left with | under p => exact p
  change Direct b at h
  cases h with
  | abs =>
    cases i with
    | erase e => exact (e a).elim
    | abs => exact Direct.abs _
  | id =>
    cases i with
    | erase e => exact (e a).elim
    | var => exact Direct.id

theorem directDown : direct.Down := by
  intro b d x y i _ s h
  have a : Sol b := by cases s.left with | under p => exact p
  change Direct d at h
  cases h with
  | abs =>
    cases i with
    | erase e => exact (e a).elim
    | abs => exact Direct.abs _
  | id =>
    cases i with
    | erase e => exact (e a).elim
    | var => exact Direct.id

theorem directBypass : direct.Bypass := by
  rintro f a k b _ ⟨_,_,d,_,e,p,q,i,r⟩ _
  cases e
  change Direct d at i
  cases i with
  | abs =>
    obtain ⟨_,eq,_⟩ := splitLam r.red
    cases eq
  | id => exact ⟨p,q.trans r,directUp,directDown,Direct.id⟩

theorem Path.skip (p : g.Path k ident) (i : g.use (v 0) b) : g.Path (ap k b) b :=
  (p.app (.nil _)).trans (.next (.beta i (.refl _ _) (.refl _ _)) (.nil _))

theorem bypassLeft (l : Approx f t) (s : Sol (ap f a))
    (p : g.Crosses (ap f a) (ap k b)) (q : h.Path t k) (m : Below a b) (z : g.Bypass) :
    Sync f t ∧ g.Path a b := by
  have parts := Parts.apps.mpr (show Below f k ∧ Below a b from
    ⟨(Directed.below ⟨_,_,.refl _,.refl _,l⟩).trans (.eq q.red.eqH),
      m⟩)
  obtain ⟨r,u,i,_,j⟩ := z s p (.inl parts)
  obtain ⟨w,e⟩ := r.idUp i l
  exact ⟨e,u.trans ((w.idAcross q).skip j)⟩

theorem bypassRight (l : Approx f t) (s : Sol f) (w : Sol (ap t a))
    (p : g.Crosses (ap t a) (ap k b)) (q : h.Path f k) (m : Below b a) (z : g.Bypass) :
    Sync f t ∧ g.Path a b := by
  have parts := Parts.apps.mpr (show Below k t ∧ Below b a from
    ⟨(Below.eq q.red.eqH.symm).trans (Directed.below ⟨_,_,.refl _,.refl _,l⟩),m⟩)
  obtain ⟨r,u,_,i,j⟩ := z w p (.inr parts)
  obtain ⟨v,e⟩ := r.idDown i l s
  exact ⟨e,u.trans ((v.idAcross q).skip j)⟩

end Rule

end RangeH.Marks.Clock
