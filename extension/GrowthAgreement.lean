import extension.WrappedPass
import extension.CallInstances
import extension.Cofinal

/- All the simulated work before the final parallel step returns
   lambdas. Thus a *present* comparison of the two results gives
   agreement. Asking for comparison one pass later is equivalent
   to the full question. -/
namespace RangeH.Marks.Wrap
open Tm Frontier Clock

variable {x y z t u a b f g w : Tm}

theorem Grow.within (p : Grow t u) : Rule.exposed.Path t u := by
  induction p with
  | refl => exact .nil _
  | trans _ _ i j => exact i.trans j
  | abs _ i => exact i.abs
  | app _ _ i j => exact i.app j
  | give =>
    exact .next (.beta (Rule.Exposed.abs _ _) (.refl _ _) (.refl _ _)) (.nil _)
  | openFn t =>
    have h : Rule.exposed.Path (ap (wk (lam (eta t))) (v 0))
        (inst (ren (inc Nat.succ) (eta t)) (v 0)) :=
      .next (.beta (Rule.Exposed.abs _ _) (.refl _ _) (.refl _ _)) (.nil _)
    rw [freshArg] at h
    exact h.abs

theorem Grow.agree (p : Grow a t) (q : Grow a u) (i : Approx t y) (j : Approx y u) :
    Sync t y ∧ H t y :=
  Rule.exposedInterval q.within p.within i j

theorem Grow.meet (p : Grow x u) (q : Grow z u) (i : Approx x y) (j : Approx y z) :
    Sync x y ∧ H x y := by
  have e := (Rule.exposedAgree (approxTrans i j) p.within q.within (.refl _ _)).1.interval i j
  exact ⟨e,e.eqH⟩

theorem Path.develop (p : Path t x) : ∃ u, Grow t u ∧ pass u = pass x := by
  obtain ⟨_,g,h⟩ := p
  exact ⟨_,g,h.pass⟩

/-- Compared with Grow.agree, insert only one complete development
    on each branch before testing the interval. -/
theorem nextFork : AntisymmetricH ↔
    ∀ a t y u, Closed a → Closed y → Grow a t → Grow a u →
      Approx (pass t) y → Approx y (pass u) → H (pass t) y := by
  constructor
  · intro h a t y u _ _ p q i j
    exact intervalCriterion.mp h _ _ _ i j
      ((p.red.trans (passRed _)).eqH.symm.trans (q.red.trans (passRed _)).eqH)
  intro h
  apply forkCriterion.mpr
  intro a x y z ca cy p q i j
  obtain ⟨t,k,l⟩ := p.develop
  obtain ⟨u,w,r⟩ := q.develop
  have e := h a t (pass y) u ca ((passRed _).bdd cy) k w
    (l.symm ▸ (passesApprox i 1 : Approx (pass x) (pass y)))
    (r.symm ▸ (passesApprox j 1 : Approx (pass y) (pass z)))
  rw [l] at e
  exact (passRed _).eqH.trans (e.trans (passRed _).eqH.symm)

/-- Replace equality of the two Grow results by literal equality
    after one complete development. -/
theorem nextJoin : AntisymmetricH ↔
    ∀ x y z t u, Closed x → Closed y → Closed z → Grow x t → Grow z u →
      pass t = pass u → Approx x y → Approx y z → H x y := by
  constructor
  · intro h x y z t u _ _ _ p q e i j
    have k := p.red.trans (passRed _)
    rw [e] at k
    exact intervalCriterion.mp h _ _ _ i j (k.eqH.trans (q.red.trans (passRed _)).eqH.symm)
  intro h
  apply joinCriterion.mpr
  intro x y z w cx cy cz p q i j
  obtain ⟨t,k,l⟩ := p.develop
  obtain ⟨u,a,r⟩ := q.develop
  exact h x y z t u cx cy cz k a (l.trans r.symm) i j

/-- A reduction invisible at some complete development already
    suffices on either side. No condition is imposed on its mate. -/
theorem invisible (l : Approx x y) (p : Red x t) (q : Red y u) (r : Approx u t)
    (s : Sync x t ∨ Sync y u) : Sync x y ∧ Sync u t := by
  rcases s with ⟨n,h⟩|⟨n,h⟩
  · have i := approxTrans (passesApprox r n) (forgetTwin h.flip)
    have e := comparableTwin (approxTrans i (passesApprox l n)) (.inr (passesMono q n))
    have a := twinInterval i (passesApprox l n) e
    exact ⟨⟨n,a.flip.trans e⟩,n,a.trans h⟩
  have i := approxTrans (forgetTwin h) (passesApprox r n)
  have e := comparableTwin (approxTrans (passesApprox l n) i) (.inl (passesMono p n))
  have a := twinInterval (passesApprox l n) i e
  exact ⟨⟨n,a⟩,n,(a.trans h).flip.trans e⟩

theorem unaligned (p : Grow a t) (q : Grow a u) (i : Approx (pass t) y)
    (j : Approx y (pass u)) (e : ¬ H (pass t) y) :
    (¬ Sync t u) ∧ (¬ Approx t u) ∧ (¬ Approx u t) ∧
    (¬ Sync a t) ∧ (¬ Sync a u) := by
  have step {x y} (h : Sync x y) : Sync (pass x) (pass y) := by
    obtain ⟨n,z⟩ := h
    refine ⟨n,?_⟩
    have w := twinPasses z 1
    rw [← passesSum,← passesSum,Nat.add_comm,passesSum,passesSum] at w
    exact w
  have bad : ¬ Sync t u := fun h => e ((step h).interval i j).eqH
  have both : ¬ (Sync a t ∨ Sync a u) := by
    intro h
    have k := invisible (.refl _ (pass a)) (passesMono q.red 1) (passesMono p.red 1)
      (approxTrans i j) (h.symm.imp step step)
    exact e (k.2.interval i j).eqH
  exact ⟨bad,fun h => bad (p.agree q h (.refl _ _)).1,
    fun h => bad (q.agree p h (.refl _ _)).1.symm,fun h => both (.inl h),fun h => both (.inr h)⟩

end RangeH.Marks.Wrap
