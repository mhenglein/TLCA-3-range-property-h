import extension.PaddedSelection
import extension.EtaPieces

/- Descending under a binder exposes towers over an open variable.
   Removing the padding gives the earlier towers, hence a normal
   form in both the open and closed cases. -/
namespace RangeH.Marks.Clock.PaddedRows
open Tm Frontier
open EtaRows (V)

inductive Tower : Tm → Prop where
  | var (i) : Tower (v i)
  | base : Tower V
  | more {f} : Tower f → Tower (wrap f)

variable {x y f a : Tm}

theorem Tower.rename (h : Tower f) (r) : Tower (ren r f) := by
  induction h generalizing r with
  | var => exact .var _
  | base => exact .base
  | more _ ih => rw [wrapRen]; exact .more (ih _)

theorem Tower.remove (h : Tower f) : ∃ t, Red f t ∧ EtaRows.Tower t := by
  induction h with
  | var => exact ⟨_,.refl _,.var _⟩
  | base => exact ⟨_,.refl _,.base⟩
  | more _ ih =>
    obtain ⟨_,p,q⟩ := ih
    exact ⟨_,(wrapRed _).trans (p.mapRen Nat.succ).apL.lam,.more q⟩

theorem Tower.single (h : Tower f) (y) : OneClass f y := by
  obtain ⟨_,p,q⟩ := h.remove
  obtain ⟨_,r,n,_⟩ := q.normal
  exact oneClassOfNormal (p.trans r) n

inductive Piece : Tm → Prop where
  | var (i) : Piece (v i)
  | abs {x : Tm} : Piece x → Piece (lam x)
  | app {f x : Tm} : Neutral f → Piece f → Piece x → Piece (ap f x)
  | hold {x : Tm} : Piece x → Piece (ap ident x)
  | feed {f x : Tm} : Tower f → Piece x → Piece (ap f x)
  | pair : Piece (ap seed seed)
  | run {x : Tm} : Tower x → Piece (start x)

namespace Piece

theorem rename (h : Piece x) (r) : Piece (ren r x) := by
  induction h generalizing r with
  | var => exact .var _
  | abs _ i => exact .abs (i _)
  | app e _ _ i j =>
    have p {t} (a : Neutral t) : Neutral (ren r t) := by
      induction a with
      | var => exact .var _
      | app _ k => exact .app k
    exact .app (p e) (i r) (j r)
  | hold _ i => exact .hold (i r)
  | feed t _ i => exact .feed (t.rename r) (i r)
  | pair => rw [ren,seedClosed.weak]; exact .pair
  | run k => rw [start,ren,ren,seedClosed.weak]; exact .run (k.rename r)

theorem atTower (h : Tower f) : Piece f := by
  cases h with
  | var => exact .var _
  | base => exact .abs (.abs (.app (.var _) (.var _) (.var _)))
  | more t => exact .abs (.feed (t.rename Nat.succ) (.hold (.var _)))

theorem seedTerm : Piece seed :=
  .abs (.abs (.abs (.app (.app (.var _)) (.app (.var _) (.var _) (.abs (.var _)))
    (.app (.var _) (.var _) (.app (.app (.var _)) (.app (.var _) (.var _) (.var _))
      (atTower (.more (.var _))))))))

theorem atOpened (h : Tower f) : Piece (opened f) :=
  .abs (.app (.app (.var _)) (.app (.var _) (.var _) (.abs (.var _)))
    (.feed (h.rename Nat.succ) (.run (.more (h.rename Nat.succ)))))

theorem sides (h : Piece (ap f a)) : Piece f ∧ Piece a := by
  cases h with
  | app _ p q => exact ⟨p,q⟩
  | hold p => exact ⟨.abs (.var _),p⟩
  | feed p q => exact ⟨atTower p,q⟩
  | pair => exact ⟨seedTerm,seedTerm⟩
  | run p => exact ⟨.pair,atTower p⟩

/-- A nonidentity turn that leaves another turn possible must
    have started with a tower applied to an argument. -/
theorem turn (h : Piece x) (p : Turn x y) :
    Piece y ∧ (IdentityCall x ∨ (∃ b, y = lam b) ∨ ∃ f a, x = ap f a ∧ Tower f) := by
  cases h with
  | var | abs => cases p
  | app e _ _ =>
    have k {x y} (d : Turn x y) (a : Neutral x) : False := by
      induction d with
      | beta => cases a with | app a => cases a
      | more _ _ i => cases a with | app a => exact i a
    exact (k p (.app e)).elim
  | hold h =>
    cases (Turn.beta (v 0) _).unique p
    exact ⟨h,.inl ⟨_,_,rfl,.refl _⟩⟩
  | pair =>
    cases dispatch.unique p
    exact ⟨.abs (atOpened (.var _)),.inr (.inl ⟨_,rfl⟩)⟩
  | run t =>
    cases (beginRun _).unique p
    exact ⟨atOpened t,.inr (.inl ⟨_,rfl⟩)⟩
  | @feed f a t d =>
    refine ⟨?_,.inr (.inr ⟨_,_,rfl,t⟩)⟩
    cases t with
    | var => cases p with | more k => cases k
    | base =>
      cases (Turn.beta (lam (ap (v 0) (v 1))) a).unique p
      exact .abs (.app (.var _) (.var _) (d.rename Nat.succ))
    | more t =>
      cases (wrapTurn _ _).unique p
      exact .feed t (.hold d)

theorem inside (h : Piece x) (e : Inside x y) : Piece y := by
  induction e with
  | refl => exact h
  | left _ i => exact i.sides.1
  | right _ i => exact i.sides.2
  | under _ i => cases i with | abs p => exact p
  | next _ p i => exact (i.turn p).1

end Piece

end RangeH.Marks.Clock.PaddedRows
