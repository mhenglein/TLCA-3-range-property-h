import extension.AlternatingRuns
import extension.CompleteRuns

/- A sufficient condition on either input alone. Compare the two
   components separately, before a root event is taken. -/
namespace RangeH.Marks.Clock
open Frontier Events

variable {x y u v a b : Tm} {i j k : Nat} {p : Nat → Nat} {s t : Nat → Tm}

/-- A monotone subsequence of k+1 positions before events.
    The run may be read forward or backward. -/
structure OrderedRun (k : Nat) (x : Tm) (p : Nat → Nat) (s : Nat → Tm) : Prop where
  order : ∃ side, ∀ i j, i < j → j ≤ k → Along side (p i) (p j)
  source : ∀ i, i ≤ k → Turns (p i) x (s i) ∧ ∃ u, Turn (s i) u
  ordered : ∀ i j, i < j → j ≤ k → Parts (s i) (s j)

theorem Sequence.same (e : Sequence k x y p s t) (a : Sol x) (b : i ≤ k) : Parts (s i) (t i) := by
  obtain ⟨u,_,⟨_,v⟩,_⟩ := e.positions i b
  exact .structural (e.shape _ b) (a.fwd u.red) v

theorem Sequence.between (e : Sequence k x y p s t) (a : Sol x) (l : i < j) (h : j ≤ k) :
    Parts (t i) (s j) := by
  induction j generalizing i with
  | zero => cases l
  | succ j ih =>
    have z := e.across j h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with d|rfl
    · have m : j ≤ k := by omega
      exact (ih d m).trans ((e.same a m).trans z)
    exact z

theorem Sequence.both (e : Sequence k x y p s t) (a : Sol x) :
    OrderedRun k x p s ∧ OrderedRun k y p t := by
  constructor
  · refine ⟨e.order,fun i h => ?_,fun i j l h => ?_⟩
    · have w := e.positions i h
      exact ⟨w.1,w.2.2.1⟩
    exact (e.same a (by omega)).trans (e.between a l h)
  refine ⟨e.order,fun i h => ?_,fun i j l h => ?_⟩
  · have w := e.positions i h
    exact ⟨w.2.1,w.2.2.2⟩
  exact (e.between a l h).trans (e.same a h)

theorem Sequence.distinct (e : Sequence k x y p s t) (h : ¬ H x y) (l : i ≤ k) (r : j ≤ k) :
    ¬ H (s i) (t j) := fun w =>
  h ((e.positions _ l).1.red.eqH.trans (w.trans (e.positions _ r).2.1.red.eqH.symm))

end RangeH.Marks.Clock
