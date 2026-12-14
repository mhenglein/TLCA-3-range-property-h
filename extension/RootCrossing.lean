import extension.OpenCalls
import extension.Slide
import extension.RunLoss

/- A crossing of an application performs an outer contraction along
   a specified reduction. It may contain many more contractions. -/
namespace RangeH.Marks.Clock
open Tm Frontier
namespace Rule

variable {g h : Rule} {t u f a k b x y z v d w : Tm} {m n : Nat}

def Crosses (g : Rule) (t u : Tm) :=
  ∃ f a b y, t = ap f a ∧ g.Path f (lam b) ∧ g.Path a y ∧ g.use b y ∧
    g.Path (inst b y) u

def Divides (g : Rule) (t u : Tm) :=
  ∃ f a k b, t = ap f a ∧ u = ap k b ∧ g.Path f k ∧ g.Path a b

theorem Path.casesApp (p : g.Path (ap f a) z) :
    g.Divides (ap f a) z ∨ g.Crosses (ap f a) z := by
  rcases p.split with ⟨_,_,rfl,x,y⟩|⟨_,_,x,y,w⟩
  · exact .inl ⟨_,_,_,_,rfl,rfl,x,y⟩
  exact .inr ⟨_,_,_,_,rfl,x,y,w⟩

theorem Crosses.cut (p : g.Crosses t u) (h : Turn t v) : g.Path v u := by
  induction h generalizing u with
  | beta =>
    obtain ⟨_,_,_,_,eq,a,b,_,q⟩ := p
    cases eq
    exact (a.atLam.plug b).trans q
  | more l _ i j =>
    obtain ⟨_,_,_,_,eq,a,b,e,q⟩ := p
    cases eq
    apply j
    obtain ⟨_,_,rfl⟩ := l.source
    rcases a.casesApp with ⟨_,_,_,_,_,z,_⟩|w
    · cases z
    exact ⟨_,_,_,_,rfl,i w,b,e,q⟩

theorem Crosses.moves (p : g.Crosses t u) (s : Sol t) (e : Complete m t w) : 0 < m := by
  obtain ⟨_,_,d,y,rfl,a,b,_⟩ := p
  have i := a.red.ap b.red
  obtain ⟨_,_,h,k⟩ := completeExists ((s.fwd i).fwd (.beta _ _))
  have := (e.project s i ⟨.next (.beta d y) h,k⟩).2.1
  omega

theorem Crosses.path (p : g.Crosses t u) : g.Path t u := by
  obtain ⟨_,_,_,_,rfl,a,b,d,q⟩ := p
  exact (a.app b).trans (.next (.beta d (.refl _ _) (.refl _ _)) q)

theorem Divides.order (p : g.Divides t u) (e : Approx t x) (s : Sol t) : Parts u x := by
  obtain ⟨_,_,_,_,rfl,rfl,p,q⟩ := p
  cases e with
  | erase d => exact (d s).elim
  | app f a =>
    exact Parts.apps.mpr ⟨(Below.eq p.red.eqH.symm).trans (Directed.below ⟨_,_,.refl _,.refl _,f⟩),
      (Below.eq q.red.eqH.symm).trans (Directed.below ⟨_,_,.refl _,.refl _,a⟩)⟩

theorem Divides.back (p : g.Divides t u) (e : Approx x t) (s : Sol x) : Parts x u := by
  obtain ⟨_,_,_,_,rfl,rfl,p,q⟩ := p
  cases e with
  | erase d => exact (d s).elim
  | app f a =>
    exact Parts.apps.mpr ⟨Directed.below ⟨_,_,.refl _,.refl _,f⟩ |>.trans (.eq p.red.eqH),
      Directed.below ⟨_,_,.refl _,.refl _,a⟩ |>.trans (.eq q.red.eqH)⟩

end Rule

end RangeH.Marks.Clock
