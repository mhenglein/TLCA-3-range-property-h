import extension.ForwardCriterion
import extension.MaskedRows
import extension.NormalTest

/- Descent under a binder also encounters iterated expansions
   of a variable, even starting from the closed recursive call. -/
namespace RangeH.Marks.Clock
open Frontier Tm OneRedex Wrap

private theorem fixedNormal {u y} (k : Red y u) (n : Normal y) : y = u := by
  induction k with
  | refl => rfl
  | step a _ i =>
    cases NormalTest.fixed n a
    exact i n

theorem redNormalAbove {f t z} (e : Red f z) (h : Normal z) (l : Below f t) : Red t z := by
  obtain ⟨_,_,p,q,d⟩ := l.directed
  obtain ⟨_,r,k⟩ := p.join e
  cases fixedNormal k h
  obtain ⟨_,v,w⟩ := followLeft d r
  cases NormalTest.full h w
  exact q.trans v

theorem oneClassOfNormal {f g z} (e : Red f z) (h : Normal z) : OneClass f g :=
  fun _ l _ => e.eqH.trans (redNormalAbove e h l).eqH.symm

theorem syncOfNormal {f g z} (e : Red f z) (h : Normal z) (l : Approx f g) : Sync f g := by
  obtain ⟨n,v⟩ := e.cofinal
  have d := NormalTest.full (fixedNormal v h ▸ h) (passesApprox l n)
  exact ⟨n,d ▸ Shape.refl _ _⟩


namespace EtaRows

inductive Tower : Tm → Prop where
  | var (i) : Tower (v i)
  | base : Tower V
  | more {f} : Tower f → Tower (eta f)

variable {x y z f a : Tm} {k i j : Nat}

theorem Tower.rename (p : Tower x) (r) : Tower (ren r x) := by
  induction p generalizing r with
  | var => exact .var _
  | base => exact .base
  | more _ ih => rw [etaRen]; exact .more (ih _)

theorem Tower.normal (p : Tower x) : ∃ t, Red x t ∧ Normal t ∧ ((∃ i, t = v i) ∨ ∃ b, t = lam b) := by
  induction p with
  | var => exact ⟨_,.refl _,.var _,.inl ⟨_,rfl⟩⟩
  | base => exact ⟨_,.refl _,.abs (.abs (.app (.var _) (.var _) (.var _))),.inr ⟨_,rfl⟩⟩
  | more _ ih =>
    obtain ⟨_,p,n,h⟩ := ih
    rcases h with ⟨_,rfl⟩|⟨b,rfl⟩
    · exact ⟨_,(p.mapRen Nat.succ).apL.lam,.abs (.app (.var _) (.var _) (.var _)),.inr ⟨_,rfl⟩⟩
    have r := Red.beta (ren (inc Nat.succ) b) (v 0)
    rw [freshArg] at r
    exact ⟨_,((p.mapRen Nat.succ).apL.trans r).lam,n,.inr ⟨_,rfl⟩⟩

theorem Tower.single (p : Tower x) (y) : OneClass x y := by
  obtain ⟨_,e,n,_⟩ := p.normal
  exact oneClassOfNormal e n

def start (x : Tm) := ap (ap seed seed) x
def opened (x : Tm) := lam (ap (ap (v 0) ident) (ap (wk x) (start (eta (wk x)))))
def frame := lam (opened (v 0))

theorem dispatch : Turn (ap seed seed) frame := .beta _ _

theorem beginRun (x) : Turn (start x) (opened x) := by
  have e := Turn.beta (opened (v 0)) x
  have z : inst (opened (v 0)) x = opened x := by
    simp only [inst,opened,start,sub,etaSub,sub_wk]
    rfl
  rw [z] at e
  exact .more dispatch e

theorem forwardsStep (f x) : Turn (ap (eta f) x) (ap f x) := by
  have h := Turn.beta (ap (wk f) (v 0)) x
  rwa [etaApp] at h

inductive Piece : Tm → Prop where
  | var (i : Nat) : Piece (v i)
  | abs {x : Tm} : Piece x → Piece (lam x)
  | app {f x : Tm} : Neutral f → Piece f → Piece x → Piece (ap f x)
  | feed {f x : Tm} : Tower f → Piece x → Piece (ap f x)
  | pair : Piece (ap seed seed)
  | run {x : Tm} : Tower x → Piece (start x)


namespace Piece

theorem rename (h : Piece x) (r) : Piece (ren r x) := by
  induction h generalizing r with
  | var => exact .var _
  | abs _ i => exact .abs (i _)
  | app e _ _ i j =>
    have p {t} (e : Neutral t) : Neutral (ren r t) := by
      induction e with
      | var => exact .var _
      | app _ i => exact .app i
    exact .app (p e) (i r) (j r)
  | feed t _ i => exact .feed (t.rename r) (i r)
  | pair => rw [ren,seedClosed.weak]; exact .pair
  | run e => rw [start,ren,ren,seedClosed.weak]; exact .run (e.rename r)

theorem seedTerm : Piece seed :=
  .abs (.abs (.abs (.app (.app (.var _)) (.app (.var _) (.var _) (.abs (.var _)))
    (.app (.var _) (.var _) (.app (.app (.var _)) (.app (.var _) (.var _) (.var _))
      (.abs (.app (.var _) (.var _) (.var _))))))))

theorem atTower (h : Tower f) : Piece f := by
  cases h with
  | var => exact .var _
  | base => exact .abs (.abs (.app (.var _) (.var _) (.var _)))
  | more p => exact .abs (.feed (p.rename Nat.succ) (.var _))

theorem atOpened (h : Tower f) : Piece (opened f) :=
  .abs (.app (.app (.var _)) (.app (.var _) (.var _) (.abs (.var _)))
    (.feed (h.rename Nat.succ) (.run (.more (h.rename Nat.succ)))))

theorem sides (h : Piece (ap f a)) : Piece f ∧ Piece a := by
  cases h with
  | app _ d e => exact ⟨d,e⟩
  | feed p e => exact ⟨atTower p,e⟩
  | pair => exact ⟨seedTerm,seedTerm⟩
  | run p => exact ⟨.pair,atTower p⟩

theorem turn (h : Piece x) (p : Turn x y) :
    Piece y ∧ ((∃ b, y = lam b) ∨ ∃ f a, x = ap (eta f) a ∧ y = ap f a ∧ Tower f) := by
  cases h with
  | var | abs => cases p
  | app e _ _ =>
    have k {x y} (d : Turn x y) (a : Neutral x) : False := by
      induction d with
      | beta => cases a with | app a => cases a
      | more _ _ i => cases a with | app a => exact i a
    exact (k p (.app e)).elim
  | pair =>
    cases dispatch.unique p
    exact ⟨.abs (atOpened (.var _)),.inl ⟨_,rfl⟩⟩
  | run t =>
    cases (beginRun _).unique p
    exact ⟨atOpened t,.inl ⟨_,rfl⟩⟩
  | @feed f a t d =>
    cases t with
    | var => cases p with | more k => cases k
    | base =>
      cases (Turn.beta (lam (ap (v 0) (v 1))) a).unique p
      exact ⟨.abs (.app (.var _) (.var _) (d.rename Nat.succ)),.inl ⟨_,rfl⟩⟩
    | more t =>
      cases (forwardsStep _ _).unique p
      exact ⟨.feed t d,.inr ⟨_,_,rfl,rfl,t⟩⟩

theorem inside (h : Piece x) (e : Inside x y) : Piece y := by
  induction e with
  | refl => exact h
  | left _ i => exact i.sides.1
  | right _ i => exact i.sides.2
  | under _ i => cases i with | abs d => exact d
  | next _ p i => exact (i.turn p).1

end Piece

end EtaRows

end RangeH.Marks.Clock
