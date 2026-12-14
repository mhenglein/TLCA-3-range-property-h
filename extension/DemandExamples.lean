import extension.GrowingDemand
import extension.DemandCriterion

/- The two examples used to separate occurrence and operator
   work both satisfy the new bound, already at radius one. -/
namespace RangeH.Marks.Clock
open Tm Frontier

theorem Iteration.demandBound (b : Bool) : DemandBound (Iteration.call (some b) 0) := by
  refine ⟨1,by decide,?_⟩
  rintro u i _ p s ⟨⟨⟨o,r⟩,_⟩,⟨d,z,q,_⟩,_⟩
  obtain ⟨w,h⟩ := o.order
  have neq : p 1 ≠ p 2 := by
    have l := h 1 2 (by decide) (by decide)
    intro a
    rw [a] at l
    cases w <;> exact Nat.lt_irrefl _ l
  have a := q 0 (by decide)
  have c := q 1 (by decide)
  exact neq (Iteration.sparse b i (o.source 1 (by decide)).1 (o.source 2 (by decide)).1
    (r 1 (by decide)) (r 2 (by decide)) a.1 c.1 a.2 c.2)

theorem Iteration.strictImprovement (b : Bool) : ∃ x, Closed x ∧ DemandBound x ∧ ¬ ActiveBound x :=
  ⟨_,Iteration.callClosed ..,Iteration.demandBound b,Iteration.noBound b⟩


namespace Hole

def force := lam (ap (v 0) ident)
def send (x : Tm) := lam (ap (v 0) (wk x))

theorem receive (x) : Red (ap force (send x)) x := by
  have z := Red.beta (ap (v 0) (wk x)) ident
  unfold inst at z
  rw [sub,show sub (push ident v) (wk x) = x from inst_wk ..] at z
  exact (Red.beta (ap (v 0) ident) (send x)).trans (z.trans (.beta (v 0) x))

/-- Even a call with a required argument can return a proper subterm. -/
theorem requiredReturn {x} (s : Sol x) :
    Required (ap force (send x)) ∧ Returns (ap force (send x)) := by
  constructor
  · refine ⟨_,_,rfl,?_,?_⟩
    · intro e
      obtain ⟨_,w,k⟩ := Guard.splitLam (identityIff.mp e)
      cases w
      obtain ⟨_,_,d,_⟩ := splitNeutral (.var _) k
      cases d
    intro e
    have t := e.eqH.symm.sol (s.back (receive x))
    have b : Red (ap force bot) (ap bot ident) := .beta _ _
    exact not_sol_bot (t.fwd b).left
  refine ⟨x,ap force (send (v 0)),?_,(by intro h; cases h),receive _⟩
  exact .right force (.abs (.right (v 0) (.here 1)))

end Hole

end RangeH.Marks.Clock
