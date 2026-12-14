import extension.FixedOperator

/- At a single event normal operators impose a real restriction.
   A nonidentity normal lambda producing an application with a
   lambda on the left must put its input in that left position. -/
namespace RangeH.Marks.Clock
open Frontier Tm OneRedex

variable {x y f g a b u v z : Tm}

private theorem neutralStill (h : Neutral x) (w : Turn x y) : False := by
  induction w with
  | beta => cases h with | app h => cases h
  | more _ _ ih _ => cases h with | app h => exact ih h

private theorem keepsNormal (h : Normal x) (r : Red x y) : x = y := by
  induction r with
  | refl => rfl
  | step p _ ih =>
    cases NormalTest.fixed h p
    exact ih h

private theorem fromInput (n : Normal f) (e : ¬ H f ident)
    (h : Turn (ap f a) (ap (lam g) b)) : a = lam g := by
  generalize eq : ap (lam g) b = t at h
  cases h with
  | more t =>
    cases n with
    | var => cases t
    | abs => cases t
    | app k _ _ => exact (neutralStill (.app k) t).elim
  | beta =>
    cases n with
    | abs k =>
      cases k with
      | var i => cases i with
        | zero => exact (e (.refl _)).elim
        | succ => cases eq
      | abs => cases eq
      | app k _ _ =>
        cases k with
        | var i => cases i with
          | zero => exact (Tm.ap.inj eq).1.symm
          | succ => cases eq
        | app => cases eq

theorem firstInput (p : Normal f) (q : Normal g) (e : ¬ H f ident)
    (h : Turn (ap f a) (ap g b)) (d : ∃ z, Turn (ap g b) z) : a = g := by
  obtain ⟨_,w⟩ := d
  cases q with
  | var => exact (neutralStill (.app (.var _)) w).elim
  | app k _ _ => exact (neutralStill (.app (.app k)) w).elim
  | abs => exact fromInput p e h

theorem normalSeparate (p : Normal f) (q : Normal g) (e : ¬ H f ident)
    (h : Turn (ap f a) (ap g b)) (d : ∃ z, Turn (ap g b) z)
    (r : Separate Red (ap f a) v) : ap f a = v := by
  cases firstInput p q e h d
  obtain ⟨_,_,rfl,l,r⟩ := r rfl
  rw [keepsNormal p l,keepsNormal q r]

theorem adjacentNormal (p : Normal f) (q : Normal g) (e : ¬ H f ident) (e' : ¬ H g ident)
    (i : ∃ t, Turn (ap f a) t) (j : ∃ t, Turn (ap g b) t)
    (d : Turn (ap f a) (ap g b) ∨ Turn (ap g b) (ap f a))
    (r : Red (ap f a) v) (s : Separate Red (ap f a) v)
    (t : Red (ap g b) u) (w : Separate Red (ap g b) u)
    (l : Approx v z) (k : Approx z u) : Twin v z := by
  apply twinInterval l k
  apply comparableTwin (approxTrans l k)
  rcases d with h|h
  · cases normalSeparate p q e h j s
    exact .inl (h.red.trans t)
  cases normalSeparate q p e' h i w
  exact .inr (h.red.trans r)

theorem Crosses.gap {x k n m s i} (h : Crosses k x m s) (w : ProperRun k x m s)
    (lt : i < k) (p : Normal (operatorOf (s i))) (q : Normal (operatorOf (s (i+1))))
    (e : m (i+1) = m i + n ∨ m i = m (i+1) + n) (pos : 0 < n) : 2 ≤ n := by
  by_cases d : n = 1
  · subst n
    obtain ⟨z,_,⟨v,u,r,a,t,b,l,g,_⟩,ne⟩ := h.edge w.1 lt
    obtain ⟨i',ti⟩ := w.1.source i (Nat.le_of_lt lt)
    obtain ⟨j',tj⟩ := w.1.source (i+1) lt
    have turns : Turn (s i) (s (i+1)) ∨ Turn (s (i+1)) (s i) := by
      have one {x y} (a : Turns 1 x y) : Turn x y := by
        cases a with | next e t => cases t; exact e
      rcases e with e|e
      · have k := i'.later j' (by omega)
        rw [show m (i+1)-m i=1 by omega] at k
        exact .inl (one k)
      have k := j'.later i' (by omega)
      rw [show m i-m (i+1)=1 by omega] at k
      exact .inr (one k)
    have f := w.2 i (Nat.le_of_lt lt)
    have d := w.2 (i+1) lt
    obtain ⟨_,_,_,_,a',b',_⟩ := w.1.ordered i (i+1) (Nat.lt_succ_self _) lt
    rw [a'] at p r a ti turns f ne
    rw [b'] at q t b tj turns d
    exact (ne (r.eqH.trans (adjacentNormal p q (fun j => f ⟨_,_,rfl,j⟩)
      (fun j => d ⟨_,_,rfl,j⟩) ti tj turns r a t b l g).eqH)).elim
  omega

end RangeH.Marks.Clock
