import extension.ThunkTrim

/- Both relations on raw terms survive this fixed-marker translation.
   Either the fork or the join can be required to finish by the
   single parallel erasure of applications ending in this marker. -/
namespace RangeH.Marks.Thunk
open Tm Frontier Clock

variable {x y z w a b t u m : Tm} {n : Nat}

theorem equality (c : Closed m) : H (encode m x) (encode m y) ↔ H x y := by
  constructor
  · intro h
    obtain ⟨_,_,p,q,e⟩ := h.join
    obtain ⟨_,r,i⟩ := (represent m _).red p
    obtain ⟨_,s,j⟩ := (represent m _).red q
    exact Join.eqH ⟨_,_,r,s,i.reflect j e⟩
  intro h
  obtain ⟨_,_,p,q,e⟩ := h.join
  exact Join.eqH ⟨_,_,(simulate c p).red,(simulate c q).red,shape m e⟩

theorem order (c : Closed m) : Below (encode m x) (encode m y) ↔ Below x y := by
  constructor
  · intro h
    obtain ⟨_,_,p,q,e⟩ := h.directed
    obtain ⟨_,r,i⟩ := (represent m _).red p
    obtain ⟨_,s,j⟩ := (represent m _).red q
    exact Directed.below ⟨_,_,r,s,i.reflect j e⟩
  intro h
  obtain ⟨_,_,p,q,e⟩ := h.directed
  exact Directed.below ⟨_,_,(simulate c p).red,(simulate c q).red,shape m e⟩

theorem delayBdd (h : Bdd n x) : Bdd n (delay x) :=
  h.mapRen (r := Nat.succ) (fun _ w => Nat.succ_lt_succ w)

theorem encodeBdd (c : Closed m) (h : Bdd n x) : Bdd n (encode m x) := by
  have cm (k) : Bdd k m := by
    rw [← c.weak id]
    exact Bdd.mapRen c (fun _ e => by omega)
  induction x generalizing n with
  | v => exact ⟨h,cm _⟩
  | lam _ i => exact delayBdd (i h)
  | ap _ _ i j => exact ⟨⟨i h.1,delayBdd (j h.2)⟩,cm _⟩

/-- Both halves of the beta diamond can be required to use the
    two phases in order, including under binders. -/
theorem criterion (c : Closed m) : AntisymmetricH ↔
    ∀ a x y z w, Closed a → Closed y →
      Path m a x → Path m a z → Path m x w → Path m z w →
      Approx x y → Approx y z → H x y := by
  constructor
  · intro h a x y z w ca cy p q i j
    exact betaCriterion.mp h a x y z w ca cy p.red q.red i.red j.red
  intro h
  apply betaCriterion.mpr
  intro a x y z w ca cy p q i j l r
  exact (equality c).mp (h _ _ _ _ _ (encodeBdd c ca) (encodeBdd c cy)
    (simulate c p) (simulate c q) (simulate c i) (simulate c j) (shape m l) (shape m r))

theorem forkCriterion (c : Closed m) : AntisymmetricH ↔
    ∀ a x y z, Closed a → Closed y →
      Path m a x → Path m a z → Approx x y → Approx y z → H x y := by
  constructor
  · intro h a x y z _ _ p q l r
    exact intervalCriterion.mp h x y z l r (p.red.eqH.symm.trans q.red.eqH)
  exact fun h => (criterion c).mpr fun a x y z _ ca cy p q _ _ => h a x y z ca cy p q

theorem joinCriterion (c : Closed m) : AntisymmetricH ↔
    ∀ x y z w, Closed x → Closed y → Closed z →
      Path m x w → Path m z w → Approx x y → Approx y z → H x y := by
  constructor
  · intro h x y z w _ _ _ p q l r
    exact intervalCriterion.mp h x y z l r (p.red.eqH.trans q.red.eqH.symm)
  exact fun h => (criterion c).mpr fun _ x y z w ca cy p q i j =>
    h x y z w (p.red.bdd ca) cy (q.red.bdd ca) i j

end RangeH.Marks.Thunk
