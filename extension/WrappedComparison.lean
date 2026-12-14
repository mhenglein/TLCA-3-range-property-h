import extension.PositiveWrappers

/- A reduction to two kinds of ordinary contractions. In particular
   the initial term is the same for both reductions and all the
   terms in the structural interval can be required to be closed. -/
namespace RangeH.Marks.Wrap
open Tm Frontier

variable {x y z w a b t u : Tm} {n : Nat}

theorem equality : H (encode x) (encode y) ↔ H x y := by
  constructor
  · intro h
    obtain ⟨_,_,p,q,e⟩ := h.join
    obtain ⟨_,r,i⟩ := (representing _).red p
    obtain ⟨_,s,j⟩ := (representing _).red q
    exact Join.eqH ⟨_,_,r,s,i.reflect j e⟩
  intro h
  obtain ⟨_,_,p,q,e⟩ := h.join
  exact Join.eqH ⟨_,_,(simulate p).red,(simulate q).red,shape e⟩

theorem order : Below (encode x) (encode y) ↔ Below x y := by
  constructor
  · intro h
    obtain ⟨_,_,p,q,e⟩ := h.directed
    obtain ⟨_,r,i⟩ := (representing _).red p
    obtain ⟨_,s,j⟩ := (representing _).red q
    exact Directed.below ⟨_,_,r,s,i.reflect j e⟩
  intro h
  obtain ⟨_,_,p,q,e⟩ := h.directed
  exact Directed.below ⟨_,_,(simulate p).red,(simulate q).red,shape e⟩

theorem etaBdd (h : Bdd n x) : Bdd n (eta x) :=
  ⟨h.mapRen (r := Nat.succ) (fun _ w => Nat.succ_lt_succ w),Nat.zero_lt_succ _⟩

theorem encodeBdd (h : Bdd n x) : Bdd n (encode x) := by
  induction x generalizing n with
  | v => exact etaBdd h
  | lam _ i => exact etaBdd (x := lam _) (i h)
  | ap _ _ i j => exact etaBdd (x := ap _ _) ⟨i h.1,j h.2⟩

/-- Both halves of the beta diamond can be required to use the
    two contractions, including under binders. -/
theorem criterion : AntisymmetricH ↔
    ∀ a x y z w, Closed a → Closed y →
      Path a x → Path a z → Path x w → Path z w →
      Approx x y → Approx y z → H x y := by
  constructor
  · intro h a x y z w ca cy p q i j
    exact betaCriterion.mp h a x y z w ca cy p.red q.red i.red j.red
  intro h
  apply betaCriterion.mpr
  intro a x y z w ca cy p q i j l r
  exact equality.mp (h _ _ _ _ _ (encodeBdd ca) (encodeBdd cy)
    (simulate p) (simulate q) (simulate i) (simulate j) (shape l) (shape r))

theorem forkCriterion : AntisymmetricH ↔
    ∀ a x y z, Closed a → Closed y →
      Path a x → Path a z → Approx x y → Approx y z → H x y := by
  constructor
  · intro h a x y z _ _ p q l r
    exact intervalCriterion.mp h x y z l r (p.red.eqH.symm.trans q.red.eqH)
  exact fun h => criterion.mpr fun a x y z _ ca cy p q _ _ => h a x y z ca cy p q

theorem joinCriterion : AntisymmetricH ↔
    ∀ x y z w, Closed x → Closed y → Closed z →
      Path x w → Path z w → Approx x y → Approx y z → H x y := by
  constructor
  · intro h x y z w _ _ _ p q l r
    exact intervalCriterion.mp h x y z l r (p.red.eqH.trans q.red.eqH.symm)
  exact fun h => criterion.mpr fun _ x y z w ca cy p q i j =>
    h x y z w (p.red.bdd ca) cy (q.red.bdd ca) i j

end RangeH.Marks.Wrap
