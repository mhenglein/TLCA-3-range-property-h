import extension.PureCriterion

/- The exclusion acts at a specified call. Once further Inside
   descents are allowed, the two obstructions agree at each length. -/
namespace RangeH.Marks.Clock
open Frontier

variable {x y z : Tm} {k l i j : Nat} {p : Nat → Nat} {s : Nat → Tm}

theorem Inside.extend (h : Inside x y) (e : Inside y z) : Inside x z := by
  induction e with
  | refl => exact h
  | left _ ih => exact ih.left
  | right _ ih => exact ih.right
  | under _ ih => exact ih.under
  | next _ w ih => exact ih.next w

theorem SentRun.refineOrTie (w : SentRun k l x p s) :
    PureRun k l x p s ∨
      (Inside x (operatorOf (s l)) ∧ Tied (operatorOf (s l))) := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no
  refine ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,?_⟩
  intro i j lt side later
  refine ⟨(w.2.2.2.2.2 i j lt side later).1,?_⟩
  intro fail
  exfalso
  have h : PureSend (p j - p l) (s l) := by
    rcases fail with f|f <;> exact f.2
  have d := w.transfer (i := i) (j := j) ⟨lt,side,later⟩ h.separate
  have a := (w.2.1.1.source l (by omega)).1.inside (.refl _)
  obtain ⟨_,_,_,_,e,_⟩ := h
  apply no
  refine ⟨?_,d⟩
  rw [e] at a ⊢
  exact a.left

def HasSent (k : Nat) (x : Tm) :=
  ∃ u p s l, Inside x u ∧ Sol u ∧ SentRun k l u p s

def HasPure (k : Nat) (x : Tm) :=
  ∃ u p s l, Inside x u ∧ Sol u ∧ PureRun k l u p s

theorem sameLength (n : 0 < k) : HasSent k x ↔ HasPure k x := by
  constructor
  · rintro ⟨u,p,s,l,i,t,w⟩
    rcases w.refineOrTie with h|⟨e,f⟩
    · exact ⟨_,_,_,_,i,t,h⟩
    obtain ⟨_,_,_,_,a,b,c⟩ := f.pure n
    exact ⟨_,_,_,_,(i.extend e).extend a,b.live,c⟩
  rintro ⟨_,_,_,_,i,t,w⟩
  exact ⟨_,_,_,_,i,t,w.sent⟩

theorem sameBound : SentBound x ↔ PureBound x := by
  refine ⟨SentBound.pure,?_⟩
  rintro ⟨k,n,h⟩
  refine ⟨k,n,?_⟩
  intro u i s p z l w
  obtain ⟨_,_,_,_,j,t,v⟩ := (sameLength (x := x) n).mp ⟨_,_,_,_,i,s,w⟩
  exact h _ j t _ _ _ v

end RangeH.Marks.Clock
