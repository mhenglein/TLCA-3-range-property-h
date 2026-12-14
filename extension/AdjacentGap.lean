import extension.AdjacentNormal
import extension.RepackedRepeat

/- A solvable adjacent pair has incompatible remaining clocks.
   When the operators can reduce, a single strict edge of the
   uniform construction already detects a tie at its input. -/
namespace RangeH.Marks.Clock
open Frontier Tm OneRedex

theorem adjacentImpossible {f g a b u v : Tm} (p : Normal f) (q : Normal g) (e : ¬ H f ident)
    (h : Turn (ap f a) (ap g b)) (d : ∃ z, Turn (ap g b) z) (s : Sol (ap f a))
    (r : Separate Red (ap f a) v) (t : Red (ap g b) u)
    (l : Approx v u ∨ Approx u v) : False := by
  cases normalSeparate p q e h d r
  have live := s.fwd h.red
  obtain ⟨n,k,run⟩ := completeExists live
  have start : Complete (n+1) (ap f a) k := ⟨.next h run.1,run.2⟩
  obtain ⟨m,_,finish⟩ := completeExists (live.fwd t)
  have lim := (run.project live t finish).2.1
  rcases l with l|l
  · have := (start.transport finish l s).1
    omega
  have := (finish.transport start l (live.fwd t)).1
  omega

namespace RepackedRows

theorem localCriterion {n : Nat} (pos : 0 < n) (x : Tm) :
    Tied x ↔ ∃ t, Repeats n x t := by
  constructor
  · intro tie
    have s := tie.live
    obtain ⟨y,l,r,e⟩ := tie
    obtain ⟨_,t,_,f,g,w,i,j⟩ := sandwich l r
    have q : Filled x t := ⟨_,_,f,w,i,j⟩
    exact ⟨_,q.repeats s (fun h => e (h.trans g.eqH.symm)) _⟩
  rintro ⟨t,w⟩
  obtain ⟨_,_,_,_,_,_,_,_,l,r⟩ := (w.2.2.2 0 pos).2.2.1
  have a := (w.1.2.1.1.source 1 pos).1.red.eqH
  have u : Below (inputRow n x) (inputRow (n-1) t) := l.below
  have v : Below (inputRow (n-1) t) (inputRow n x) := r.below.trans (.eq a.symm)
  have d := (decode n x).eqH
  have k := (decode (n-1) t).eqH
  refine ⟨t,(Below.eq d.symm).trans ((u.app (.refl ident)).trans (.eq k)),
    (Below.eq k.symm).trans ((v.app (.refl ident)).trans (.eq d)),?_⟩
  intro h
  exact w.2.2.1 (.app ((iterRed n).eqH.trans (iterRed _).eqH.symm) (.abs (h.mapRen Nat.succ)))

end RepackedRows
end RangeH.Marks.Clock
