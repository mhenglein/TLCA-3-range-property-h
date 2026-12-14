import extension.Factor

/- A local preservation test. A term is protected when no pruning
   below it belongs to a distinct, mutually comparable H-class. -/
namespace RangeH.Marks
open Tm Guard Frontier

/-- A one-hole context. A lambda above the hole may bind indices
    in the term inserted there. -/
inductive Slot : (Tm → Tm) → Prop where
  | hole : Slot id
  | abs {f} : Slot f → Slot (fun t => lam (f t))
  | left {f} : Slot f → (x : Tm) → Slot (fun t => ap (f t) x)
  | right {f} : (x : Tm) → Slot f → Slot (fun t => ap x (f t))

def Protected (a : Tm) := ∀ ⦃t⦄, Approx t a → Below a t → H a t

variable {a b t u : Tm} {f g : Tm → Tm}

theorem Slot.compose (p : Slot f) (q : Slot g) : Slot (fun t => f (g t)) := by
  induction p with
  | hole => exact q
  | abs _ ih => exact .abs ih
  | left _ x ih => exact .left ih x
  | right x _ ih => exact .right x ih

theorem Slot.transport (p : Slot f) (e : Transport a b) : Transport (f a) (f b) := by
  induction p with
  | hole => exact e
  | abs _ ih => exact .abs ih
  | left _ _ ih => exact .app ih (.red (.refl _))
  | right _ _ ih => exact .app (.red (.refl _)) ih

theorem Slot.eqH (p : Slot f) (e : H a b) : H (f a) (f b) := by
  induction p with
  | hole => exact e
  | abs _ ih => exact .abs ih
  | left _ _ ih => exact .app ih (.refl _)
  | right _ _ ih => exact .app (.refl _) ih

theorem Slot.approx (p : Slot f) (e : Approx a b) : Approx (f a) (f b) := by
  induction p with
  | hole => exact e
  | abs _ ih => exact .abs ih
  | left _ _ ih => exact .app ih (.refl _ _)
  | right _ _ ih => exact .app (.refl _ _) ih

theorem Protected.pull (p : Protected a) (e : Transport b a) : Protected b := by
  intro t d r
  obtain ⟨_,h,k⟩ := e.prune d
  exact e.eqH.trans ((p h ((Below.congr e.eqH k.eqH).mp r)).trans k.eqH.symm)

/-- Descend to a protected pruning still comparable both ways.
    The pruning is allowed to have a different H-class. -/
theorem protectedPruning (a) : ∃ t, Approx t a ∧ Below a t ∧ Protected t := by
  have aux (n) (a) (h : liveSize a ≤ n) :
      ∃ t, Approx t a ∧ Below a t ∧ Protected t := by
    induction n using Nat.strongRecOn generalizing a with
    | ind n ih =>
      by_cases p : Protected a
      · exact ⟨a,.refl _ _,.refl _,p⟩
      apply Classical.byContradiction
      intro bad
      apply p
      intro t d r
      rcases liveCompare d with lt|⟨_,k⟩
      · obtain ⟨u,q,j,g⟩ := ih _ (Nat.lt_of_lt_of_le lt h) t (Nat.le_refl _)
        exact (bad ⟨u,approxTrans q d,r.trans j,g⟩).elim
      exact k.eqH.symm
  exact aux _ a (Nat.le_refl _)

/-- The only changes in a factorisation that could lose protection. -/
def CopyPreserves :=
  ∀ ⦃f⦄, Slot f → ∀ a, (¬ Indivisible a) →
    Protected (f (duplicate a)) → Protected (f (box a a))

theorem Factor.preserve (h : CopyPreserves) (e : Factor a b)
    (q : Slot f) (p : Protected (f a)) : Protected (f b) := by
  induction e generalizing f with
  | back r => exact p.pull (q.transport (.red r))
  | affine l => exact p.pull (q.transport (.expand (.inl l)))
  | copy a =>
    by_cases g : Indivisible a
    · have k := Transport.expand (b := box (v 0) (v 0)) (.inr g)
      rw [inst,Code.boxSub] at k
      exact p.pull (q.transport k)
    exact h q a g p
  | abs _ ih => exact ih (q.compose (.abs .hole)) p
  | @app a b x y _ _ ih ik =>
    exact ik (q.compose (.right b .hole)) (ih (q.compose (.left .hole x)) p)
  | trans _ _ ih ik => exact ik q (ih q p)

private theorem Protected.classEq (h : CopyPreserves) (p : Protected t)
    (l : Below t a) (r : Below a t) : H t a := by
  obtain ⟨_,_,u,v,e⟩ := r.directed
  have k : Protected _ := (Factor.ofRed v).preserve h .hole p
  exact v.eqH.trans ((k e ((Below.congr v.eqH u.eqH).mp l)).trans u.eqH.symm)

/-- Global antisymmetry is equivalent to preservation of protection
    by contracting a single fixed duplicator, in arbitrary contexts. -/
theorem protectionCriterion : AntisymmetricH ↔ CopyPreserves := by
  constructor
  · intro h _ _ _ _ _ t d r
    exact h _ _ r (Directed.below ⟨_,_,.refl _,.refl _,d⟩)
  intro h a b l r
  obtain ⟨t,e,k,p⟩ := protectedPruning a
  have d := Directed.below ⟨_,_,.refl _,.refl _,e⟩
  exact (p.classEq h d k).symm.trans (p.classEq h (d.trans l) (r.trans k))

end RangeH.Marks
