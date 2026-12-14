import extension.ActiveCriterion
import extension.RunExamples

/- The old example with arbitrarily long nonidentity selections
   passes the new test. All but the final step in each reachable
   run must discard the argument at a literal lambda. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard

namespace Towers

inductive Idle : Tm → Prop where
  | var (i : Nat) : Idle (v i)
  | abs {x} : Idle x → Idle (lam x)
  | app {f x} : Neutral f → Idle f → Idle x → Idle (ap f x)
  | drop {x} : Idle x → Idle (wrap false x)
  | self : Idle (ap (seed false) (seed false))
  | recur {x} : Idle x → Idle (call false x)

variable {x y f a b u : Tm} {m n : Nat}

theorem Idle.seedTerm : Idle (seed false) :=
  .abs (.abs (.abs (.app (.var _) (.var _)
    (.app (.app (.var _)) (.app (.var _) (.var _) (.var _)) (.drop (.var _))))))

theorem Idle.rename (h : Idle x) (r) : Idle (ren r x) := by
  induction h generalizing r with
  | var => exact .var _
  | abs _ i => exact .abs (i _)
  | app e _ _ i j =>
    have p {t} (e : Neutral t) : Neutral (ren r t) := by
      induction e with
      | var => exact .var _
      | app _ i => exact .app i
    exact .app (p e) (i r) (j r)
  | drop _ i =>
    simp only [wrap,Bool.false_eq_true,if_false,ren,ren_wk]
    exact .drop (i r)
  | self => exact .self
  | recur _ i => exact .recur (i _)

theorem Idle.sides (h : Idle (ap f x)) : Idle f ∧ Idle x := by
  cases h with
  | app _ h k => exact ⟨h,k⟩
  | drop h => exact ⟨.abs (h.rename _),.abs (.var _)⟩
  | self => exact ⟨seedTerm,seedTerm⟩
  | recur h => exact ⟨.self,h⟩

theorem Idle.turn (h : Idle x) (p : Turn x y) :
    Idle y ∧ ((Uses x ∨ Inner x) → ∃ a, y = lam a) := by
  cases h with
  | var | abs => cases p
  | app e _ _ =>
    have k {x y} (d : Turn x y) (a : Neutral x) : False := by
      induction d with
      | beta => cases a with | app a => cases a
      | more _ _ i => cases a with | app a => exact i a
    exact (k p (.app e)).elim
  | drop d =>
    cases (fires false _).unique p
    refine ⟨d,?_⟩
    rintro (⟨_,_,_,_,e,k,t⟩|⟨_,_,_,e,k⟩)
    · cases e
      cases k with
      | nil => exact (t _ rfl).elim
      | next v => cases v
    cases e
    cases k
  | self =>
    cases (Turn.beta _ _).unique p
    exact ⟨.abs (.abs (.app (.var _) (.var _) (.recur (.drop (.var _))))),fun _ => ⟨_,rfl⟩⟩
  | recur d =>
    cases (opens false _).unique p
    exact ⟨.abs (.app (.var _) (.var _) (.recur (.drop (d.rename _)))),fun _ => ⟨_,rfl⟩⟩

theorem Idle.inside (h : Idle x) (e : Inside x y) : Idle y := by
  induction e with
  | refl => exact h
  | left _ i => exact i.sides.1
  | right _ i => exact i.sides.2
  | under _ i => cases i with | abs d => exact d
  | next _ p i => exact (i.turn p).1

theorem Idle.last (h : Idle x) (p : Turns m x y) (d : Uses y ∨ Inner y)
    (r : Turns n x u) (l : m < n) (e : Turn u a) : False := by
  induction p generalizing n with
  | nil =>
    cases r with
    | nil => cases l
    | next r k =>
      obtain ⟨_,rfl⟩ := (h.turn r).2 d
      cases k with
      | nil => cases e
      | next z => cases z
  | next p _ i =>
    cases r with
    | nil => cases l
    | next r k =>
      cases p.unique r
      exact i (h.turn p).1 d k (Nat.lt_of_succ_lt_succ l)

theorem activeBound : ActiveBound (start false) := by
  refine ⟨1,by decide,?_⟩
  rintro a e _ f s ⟨⟨r,_⟩,d⟩
  have w : Uses (s 1) ∨ Inner (s 1) := d.imp_right (fun h => h 1 (by decide))
  have g := (Idle.recur (.abs (.var 0))).inside e
  obtain ⟨p,_⟩ := r.source 1 (by decide)
  obtain ⟨b,h⟩ := r.order
  cases b with
  | true =>
    obtain ⟨u,_,i⟩ := r.source 2 (by decide)
    exact g.last p w u (h 1 2 (by decide) (by decide)) i
  | false =>
    obtain ⟨u,_,i⟩ := r.source 0 (by decide)
    exact g.last p w u (h 0 1 (by decide) (by decide)) i

theorem stronger : ∃ x, Closed x ∧ ActiveBound x ∧ ¬ ChainBound x :=
  ⟨_,closed false,activeBound,unbounded⟩

end Towers

end RangeH.Marks.Clock
