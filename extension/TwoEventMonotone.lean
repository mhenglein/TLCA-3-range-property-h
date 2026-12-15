import extension.TwoEventPeak

/- Any representative, including any way of naming all its nodes
   by nonempty words, must admit the two strict staircases. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index
open Frontier RangeH.Marks.Clock.TwoEvent.History.L

variable {x y a b : L} {m n i j k : Nat} {rs : List Word}

theorem necessary (h : Tied x.raw) (v : Rich x) (k) :
    ∃ m t rs, Visit m x t ∧ Sol t.raw ∧ Tape t rs ∧ RiseFall rs k := by
  obtain ⟨_,l,r,e⟩ := h
  obtain ⟨_,_,_,p,q,g,i,j⟩ := sandwich l r
  obtain ⟨_,a,u,d⟩ := Trip.label g x rfl
  obtain ⟨_,b,w,f⟩ := Trip.label p x rfl
  rw [← d] at j
  rw [← f] at i
  have bad : ¬ Aim.interval.agrees x.raw x.raw a.raw b.raw := by
    intro v
    have t := v _ i j
    rw [f] at t
    exact e (p.eqH.trans (t.trans q.eqH.symm))
  have same : Match Eq x x := by
    have refl (u : L) : Match Eq u u := by
      induction u with
      | v => exact .var _ rfl
      | lam _ _ j => exact .abs rfl j
      | ap _ _ _ i j => exact .app rfl i j
    exact refl _
  obtain ⟨_,D,_,m,n,s⟩ := peaks same u w (approxTrans i j) v v bad
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sol,visit,t⟩ := s D (Nat.le_refl _) k
  obtain ⟨_,tp,both⟩ := t.both m n
  exact ⟨_,_,_,visit,sol,tp,both⟩

def Rising (x : L) :=
  ∀ ⦃p q y z⦄, Pop x p y → Pop y q z → p.length ≤ q.length

theorem enlargeVisit (v : Visit m x y) (t : m ≤ n) : Visit n x y := by
  induction v with
  | here => exact .here
  | pop _ p k i => exact .pop i p (Nat.lt_of_lt_of_le k t)
  | left _ i => exact .left i
  | right _ i => exact .right i
  | under _ i => exact .under i

private theorem orderedTape (e : Visit m x y) (w : ∀ n t, Visit n x t → Rising t)
    (p : Tape y rs) (l : i < j) (r : j < rs.length) : size rs i ≤ size rs j := by
  induction p generalizing i j m with
  | stop => simp at r
  | @next y z p ps a b t =>
    have step : Visit (m+Operand.fuel p+1) x z := .pop (enlargeVisit e (by omega)) a (by omega)
    cases j with
    | zero => omega
    | succ j =>
      have r' := Nat.lt_of_succ_lt_succ r
      cases i with
      | succ i => exact t step (Nat.lt_of_succ_lt_succ l) r'
      | zero =>
        cases b with
        | stop => simp at r'
        | next b c =>
          have h := w _ _ e a b
          cases j with
          | zero => exact h
          | succ j => exact Nat.le_trans h (t step (Nat.zero_lt_succ _) r')

theorem monotone (v : Rich x) (h : ∀ n t, Visit n x t → Rising t) : ¬ Tied x.raw := by
  intro t
  obtain ⟨_,_,_,d,_,p,_,_,_,_,r,_,a⟩ := necessary t v 0
  cases a with
  | stop k l => exact Nat.not_lt_of_ge (orderedTape d h p k r) l

end RangeH.Marks.Clock.TwoEvent.History.Index
