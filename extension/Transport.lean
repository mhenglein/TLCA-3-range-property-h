import extension.Pruning

/- Transport prunings in the direction of any reduction. In reverse
   allow a contraction that uses its argument at most once or whose
   argument admits no H-distinct solvable pruning. -/
namespace RangeH.Marks
open Tm Frontier Code

/-- Each constructor preserves H-equality. Only the reverse direction
    of β has a restriction. -/
inductive Transport : Tm → Tm → Prop where
  | red {a b} : Red a b → Transport a b
  | fill {a b} : Filling a b → Transport a b
  | expand {b x} : (uses 0 b ≤ 1 ∨ Indivisible x) →
      Transport (inst b x) (ap (lam b) x)
  | abs {a b} : Transport a b → Transport (lam a) (lam b)
  | app {a b x y} : Transport a b → Transport x y → Transport (ap a x) (ap b y)
  | trans {a b c} : Transport a b → Transport b c → Transport a c

variable {a b c x y z : Tm}

theorem Transport.eqH (p : Transport a b) : H a b := by
  induction p with
  | red h => exact h.eqH
  | fill h => exact h.eqH
  | expand => exact (H.beta _ _).symm
  | abs _ ih => exact .abs ih
  | app _ _ ih ik => exact .app ih ik
  | trans _ _ ih ik => exact .trans ih ik

/-- After moving the top, any pruning can be moved below the new top,
    keeping both its H-class and the same transport property. -/
theorem Transport.prune (p : Transport a b) (e : Approx x a) :
    ∃ y, Approx y b ∧ Transport x y := by
  induction p generalizing x with
  | red h =>
    obtain ⟨_,r,f⟩ := followRight e h
    exact ⟨_,f,.red r⟩
  | fill h => exact ⟨_,approxTrans e h.approx,.red (.refl _)⟩
  | @expand u v h =>
    obtain ⟨c,d,l,r,w,keep,t⟩ := liftPruning (a := v) (b := u) (k := 0) e h
    refine ⟨_,.app (.abs l) r,.trans (.fill t) (.expand ?_)⟩
    rcases h with s|s
    · exact .inl (Nat.le_trans w s)
    exact .inr (by rw [keep s]; exact s)
  | abs _ ih =>
    cases e with
    | abs h =>
      obtain ⟨_,r,f⟩ := ih h
      exact ⟨_,.abs r,.abs f⟩
    | erase u _ => exact ⟨_,.erase u (by simp),.red (.refl _)⟩
  | app _ _ ih ik =>
    cases e with
    | app h k =>
      obtain ⟨_,r,f⟩ := ih h
      obtain ⟨_,t,g⟩ := ik k
      exact ⟨_,.app r t,.app f g⟩
    | erase u _ => exact ⟨_,.erase u (by simp),.red (.refl _)⟩
  | trans _ _ ih ik =>
    obtain ⟨_,r,f⟩ := ih e
    obtain ⟨_,t,g⟩ := ik r
    exact ⟨_,t,.trans f g⟩

/-- Pull y into x to obtain a smaller interval whose top is y.
    A change of H-class strictly decreases the live size of the top. -/
theorem Transport.interval (p : Transport z x) (e : Approx x y) (d : Approx y z) :
    H x y := by
  have aux (n) (x y z) (h : liveSize z ≤ n)
      (p : Transport z x) (e : Approx x y) (d : Approx y z) : H x y := by
    induction n using Nat.strongRecOn generalizing x y z with
    | ind n ih =>
      rcases liveCompare d with lt | ⟨_,t⟩
      · obtain ⟨v,k,q⟩ := p.prune d
        have g := ih _ (Nat.lt_of_lt_of_le lt h) v x y (Nat.le_refl _) q k e
        exact g.symm.trans q.eqH.symm
      exact p.eqH.symm.trans t.eqH.symm
  exact aux _ x y z (Nat.le_refl _) p e d

/-- One side of a β peak may be completely arbitrary. The upper side
    has to permit transport back to the common source. -/
theorem transportPeak (u : Red a x) (v : Transport z a) (e : Approx x y) (d : Approx y z) :
    H x y := (v.trans (.red u)).interval e d

/-- The preorder obtained by allowing structural enlargement along
    with transport. No quotient of the terms is used. -/
def Liftable (a b : Tm) := ∃ x, Transport a x ∧ Approx x b

theorem Liftable.refl (a) : Liftable a a :=
  ⟨a,.red (.refl _),.refl _ _⟩

theorem Liftable.abs (p : Liftable a b) : Liftable (lam a) (lam b) := by
  obtain ⟨_,l,r⟩ := p
  exact ⟨_,.abs l,.abs r⟩

theorem Liftable.app (p : Liftable a b) (q : Liftable x y) : Liftable (ap a x) (ap b y) := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,m,s⟩ := q
  exact ⟨_,.app l m,.app r s⟩

theorem Liftable.prune (p : Liftable a b) (e : Approx x a) :
    ∃ y, Approx y b ∧ H x y := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,m,s⟩ := l.prune e
  exact ⟨_,approxTrans m r,s.eqH⟩

theorem Liftable.trans (l : Liftable a b) (r : Liftable b c) : Liftable a c := by
  obtain ⟨_,p,e⟩ := l
  obtain ⟨_,q,d⟩ := r
  obtain ⟨_,u,v⟩ := q.prune e
  exact ⟨_,p.trans v,approxTrans u d⟩

theorem Liftable.below (h : Liftable a b) : Below a b := by
  obtain ⟨_,p,e⟩ := h
  exact (Below.eq p.eqH).trans (Directed.below ⟨_,_,.refl _,.refl _,e⟩)

theorem Liftable.antisymm (l : Liftable a b) (r : Liftable b a) : H a b := by
  obtain ⟨_,p,e⟩ := l
  obtain ⟨_,q,d⟩ := r
  obtain ⟨_,u,v⟩ := q.prune e
  exact (p.eqH.trans v.eqH).trans (((p.trans v).interval u d).trans q.eqH.symm)

theorem liftCertificate (p : Red a x) (q : Transport y b) (e : Approx x y) :
    Liftable a b := by
  obtain ⟨_,r,h⟩ := q.prune e
  exact ⟨_,(Transport.red p).trans h,r⟩

end RangeH.Marks
