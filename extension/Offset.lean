import extension.MarkerSites

/- Peel a nonempty stack on just one side. The two applications
   have the same marker and their operators come from one source.
   At a strict site the operators below the stack cannot already
   be structurally comparable in either direction. -/
namespace RangeH.Marks.Thunk
open Tm Frontier Guard Clock
open Clock.Rule

def Ahead (a b : Tm) :=
  ∃ f n, returns.Path f (delay (tower ident n (ap a ident))) ∧ returns.Path f b

def Offset (a b : Tm) := Ahead a b ∨ Ahead b a

def Call (a : Tm) := ∃ f x, a = ap f (delay x)

def Site (g h : Tm) :=
  Call g ∧ Call h ∧ Sol (ap g ident) ∧
    ∃ a b, Offset a b ∧ Trim ident a g ∧ Trim ident b h ∧
      ¬ Approx a b ∧ ¬ Approx b a

variable {t u f g h a b x y z w : Tm} {i : Nat}

theorem Ahead.paths (p : Ahead a b) :
    ∃ f n, returns.Path (ap f ident) (tower ident (n+1) (ap a ident)) ∧
      returns.Path (ap f ident) (ap b ident) := by
  obtain ⟨f,n,l,r⟩ := p
  exact ⟨f,n,l.app (.nil _),r.app (.nil _)⟩

theorem Ahead.eqH (p : Ahead a b) : H (ap a ident) (ap b ident) := by
  obtain ⟨f,n,l,r⟩ := p.paths
  exact (l.red.trans (towerRun _ _ _).red).eqH.symm.trans r.red.eqH

theorem Offset.eqH (p : Offset a b) : H (ap a ident) (ap b ident) :=
  p.elim Ahead.eqH fun h => h.eqH.symm

theorem Ahead.sync (p : Ahead a b) (e : Approx a b ∨ Approx b a) :
    Sync (ap a ident) (ap b ident) := by
  obtain ⟨f,n,l,r⟩ := p.paths
  rcases e with e|e
  · exact (finishRuns (.refl _ _) r l (.nil _) (towerRun _ _ _)
      (.app e (.refl _ _)) returning.bypass returning.bypass).2
  exact (finishRuns (.refl _ _) l r (towerRun _ _ _) (.nil _)
    (.app e (.refl _ _)) returning.bypass returning.bypass).2.symm

theorem Offset.sync (p : Offset a b) (e : Approx a b ∨ Approx b a) :
    Sync (ap a ident) (ap b ident) := by
  rcases p with p|p
  · exact p.sync e
  exact (p.sync e.symm).symm

theorem Ahead.right (p : Ahead a b) : ∃ t, returns.Path b (lam t) := by
  obtain ⟨f,n,l,r⟩ := p
  obtain ⟨_,u,e⟩ := l.cross r
  obtain ⟨_,rfl,_⟩ := u.under
  exact ⟨_,e⟩

theorem Ahead.call (p : Ahead a b) (k : Trim ident b h) (d : Plain (ap h ident)) :
    Call h := by
  rcases d.marked with ⟨_,rfl⟩|w
  · obtain ⟨_,r⟩ := p.right
    rw [k.atVar] at r
    cases variableFixed r.red
  exact w

theorem Offset.calls (p : Offset a b) (k : Trim ident a g) (l : Trim ident b h)
    (d : Plain (ap g ident)) (e : Plain (ap h ident)) (i : Approx g h) (s : Sol g) :
    Call g ∧ Call h := by
  cases i with
  | erase v => exact (v s).elim
  | app =>
    rcases d.marked with ⟨_,c⟩|v
    · cases c
    rcases e.marked with ⟨_,c⟩|w
    · cases c
    exact ⟨v,w⟩
  | abs => rcases d.marked with ⟨_,c⟩|⟨_,_,c⟩ <;> cases c
  | var j =>
    have v : Call (v j) := by
      rcases p with p|p
      · exact p.call l e
      exact p.call k d
    obtain ⟨_,_,h⟩ := v
    cases h

theorem Site.eqH (p : Site g h) : H (ap g ident) (ap h ident) := by
  obtain ⟨_,_,_,_,_,e,k,l,_⟩ := p
  exact (H.app k.par.red.eqH.symm (.refl _)).trans
    (e.eqH.trans (.app l.par.red.eqH (.refl _)))

/-- The remaining test refers to open operators, at a fixed argument. -/
def Test := ∀ g y h, Site g h → Approx g y → Approx y h → H (ap g ident) (ap y ident)

theorem testOf (p : AntisymmetricH) : Test := by
  intro g y h k i j
  exact intervalCriterion.mp p _ _ _ (.app i (.refl _ _)) (.app j (.refl _ _)) k.eqH

theorem Test.site (d : Test) (p : Offset a b) (k : Trim ident a g) (l : Trim ident b h)
    (u : Plain (ap g ident)) (v : Plain (ap h ident)) (s : Sol (ap g ident))
    (i : Approx (ap g ident) y) (j : Approx y (ap h ident)) : H (ap g ident) y := by
  by_cases c : Approx a b ∨ Approx b a
  · have t := ((k.app (.refl _ ident)).sync.symm.trans (p.sync c)).trans
      (l.app (.refl _ ident)).sync
    exact (t.interval i j).eqH
  have sy := i.sol s
  cases i with
  | erase t => exact (t s).elim
  | app e r =>
    cases NormalTest.full (.abs (.var _)) r
    cases j with
    | erase t => exact (t sy).elim
    | app q =>
      obtain ⟨m,n⟩ := p.calls k l u v (approxTrans e q) s.left
      exact d _ _ _ ⟨m,n,s,_,_,p,k,l,fun z => c (.inl z),fun z => c (.inr z)⟩ e q

end RangeH.Marks.Thunk
