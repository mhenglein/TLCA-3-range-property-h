import extension.CallInstances

/- Copy reductions in the other direction when permission passes
   upward at live redexes. The opposite path can use any rule. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard
namespace Rule

variable {g h : Rule} {t u a b f k x y z d w : Tm}

def Up (g : Rule) :=
  ∀ ⦃b d x y⦄, Approx b d → Approx x y → Sol (ap (lam b) x) → g.use b x → g.use d y

theorem Dev.copyUp (p : g.Dev x t) (k : g.Up) (l : Approx x y) :
    ∃ u, g.Dev y u ∧ Paired x y t u := by
  induction p generalizing y with
  | var => exact ⟨_,.refl _ _,pairRefl l⟩
  | abs p i =>
    cases l with
    | erase e => exact ⟨_,.refl _ _,.erase e (.lam p.par) (.refl _)⟩
    | abs l =>
      obtain ⟨_,h,w⟩ := i l
      exact ⟨_,.abs h,.abs w⟩
  | app p q i j =>
    cases l with
    | erase e => exact ⟨_,.refl _ _,.erase e (.ap p.par q.par) (.refl _)⟩
    | app a b =>
      obtain ⟨_,h,w⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      exact ⟨_,.app h s,.app w t⟩
  | @beta b d x z e p q i j =>
    by_cases s : Sol (ap (lam b) x)
    · cases l with
      | erase a => exact (a s).elim
      | app a c =>
        cases a with
        | erase t => exact (t s.left).elim
        | abs a =>
          obtain ⟨_,f,w⟩ := i a
          obtain ⟨_,u,t⟩ := j c
          exact ⟨_,.beta (k a c s e) f u,.beta w t⟩
    exact ⟨_,.refl _ _,.erase s (.beta p.par q.par) (.refl _)⟩

theorem Path.copyUp (p : g.Path x t) (k : g.Up) (l : Approx x y) :
    ∃ u, g.Path y u ∧ Approx t u ∧ (Sync t u → Sync x y) := by
  induction p generalizing y with
  | nil => exact ⟨_,.nil _,l,id⟩
  | next h _ i =>
    obtain ⟨_,q,r⟩ := h.copyUp k l
    obtain ⟨_,m,n,d⟩ := i r.shape.2
    exact ⟨_,.next q m,n,fun e => r.sync.mpr (d e)⟩

theorem Path.idFixed (p : g.Path ident t) : t = ident := by
  obtain ⟨_,rfl,h⟩ := splitLam p.red
  rw [variableFixed h]
  rfl

theorem Path.idAcross (p : g.Path t ident) (q : h.Path t f) : g.Path f ident := by
  obtain ⟨_,r,j⟩ := p.cross q
  rwa [r.idFixed] at j

theorem Path.idUp (p : g.Path t ident) (k : g.Up) (l : Approx t u) :
    g.Path u ident ∧ Sync t u := by
  obtain ⟨_,r,i,j⟩ := p.copyUp k l
  cases NormalTest.full (.abs (.var 0)) i
  exact ⟨r,j (.refl _)⟩

theorem Path.idDown (p : g.Path u ident) (k : g.Down) (l : Approx t u) (s : Sol t) :
    g.Path t ident ∧ Sync t u := by
  obtain ⟨_,r,i,j⟩ := p.copy k l
  have a := s.fwd r.red
  cases i with
  | erase e => exact (e a).elim
  | abs i =>
    cases i with
    | erase e => cases a with | under a => exact (e a).elim
    | var => exact ⟨r,j (.refl _)⟩

end Rule

end RangeH.Marks.Clock
