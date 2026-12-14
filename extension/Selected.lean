import extension.Single

/- Two ways to deal with a selected redex around the change. If
   selection on an enclosing lambda changes, its new body can itself
   force agreement after one pass. -/
namespace RangeH.Marks.Clock
open Tm Frontier

variable {x y t u v a b f : Tm} {G : BinderTest} {p : Contraction}
  {C : Context} {w : Bool}

theorem Disagree.across (d : Disagree x y u v) : ¬ Sync x u ∧ ¬ Sync y v := by
  obtain ⟨l,p,q,r,e⟩ := d
  constructor
  · rintro ⟨n,h⟩
    have g := passesApprox l n
    have k := passesApprox r n
    have i := approxTrans k (forgetTwin h.flip)
    have j := comparableTwin (approxTrans i g) (.inr (passesMono q n))
    have a := twinInterval i g j
    exact e ⟨⟨_,a.flip.trans j⟩,⟨_,a.trans h⟩⟩
  rintro ⟨n,h⟩
  have g := passesApprox l n
  have k := passesApprox r n
  have i := approxTrans g (forgetTwin h)
  have j := comparableTwin (approxTrans i k) (.inl (passesMono p n))
  have a := twinInterval i k j
  exact e ⟨⟨_,a.trans h.flip⟩,⟨_,a.flip.trans j⟩⟩

theorem Disagree.noStepSync (d : Disagree x y u v)
    (e : (x = p.start ∧ u = p.finish) ∨ (y = p.start ∧ v = p.finish)) :
    ¬ Sync p.start p.finish := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact d.across.1
  exact d.across.2

def Once (t u : Tm) := Twin (pass t) (pass u) ∧ ∀ a, Twin (pass (ap t a)) (pass (ap u a))

theorem Once.abs (h : Twin (pass t) (pass u)) : Once (lam t) (lam u) :=
  ⟨.abs h,fun _ => h.plug (.refl _ _)⟩

theorem Once.left (h : Once t u) : Once (ap t a) (ap u a) :=
  ⟨h.2 _,fun _ => .app (h.2 _) (.refl _ _)⟩

theorem Once.right (h : Twin (pass t) (pass u)) : Once (ap f t) (ap f u) := by
  have j : Twin (pass (ap f t)) (pass (ap f u)) := by
    cases f with
    | lam => exact (Shape.refl _ _).plug h
    | v | ap => exact .app (.refl _ _) h
  exact ⟨j,fun _ => .app j (.refl _ _)⟩

theorem Context.par (C : Context) (h : Par t u) : Par (C.atTerm t) (C.atTerm u) := by
  induction C with
  | hole => exact h
  | abs _ i => exact .lam i
  | left _ _ i => exact .ap i (.refl _)
  | right _ _ i => exact .ap (.refl _) i

def BinderTest.Settled (G : BinderTest) := ∀ ⦃b d⦄, G.test b = true → Par b d → Twin b d

theorem Context.clearOrOnce (l : G.Settled) (h : Par t u) (C : Context) (w) :
    C.clear G w t u ∨ Once (C.atTerm t) (C.atTerm u) := by
  induction C generalizing w with
  | hole => exact .inl trivial
  | abs c i =>
    rcases i false with k|k
    · by_cases e : G.test (c.atTerm u) = true
      · have r := c.par h
        have g := l e (Par.complete_of_par r)
        have z := l e (Par.complete_refl _)
        exact .inr (.abs (g.flip.trans z))
      have z : G.test (c.atTerm t) ≠ true := fun g => e (G.step (c.par h) g)
      exact .inl ⟨fun _ => (Bool.eq_false_iff.mpr z).trans (Bool.eq_false_iff.mpr e).symm,k⟩
    exact .inr (.abs k.1)
  | left _ _ i => exact (i true).imp id Once.left
  | right _ _ i => exact (i false).imp id (fun k => Once.right k.1)

theorem Disagree.clear (d : Disagree x y u v)
    (e : (x = p.start ∧ u = p.finish) ∨ (y = p.start ∧ v = p.finish)) (l : G.Settled) :
    p.ctx.clear G false (ap (lam p.body) p.arg) (inst p.body p.arg) := by
  rcases Context.clearOrOnce l (Par.beta (Par.refl p.body) (Par.refl p.arg)) p.ctx false with k|k
  · exact k
  exact (d.noStepSync e ⟨1,k.1⟩).elim


theorem Disagree.swapLeft {a b} (d : Disagree x y u v) (l : Twin x a) (r : Twin u b)
    (p : Red a b) : Disagree a y b v := by
  obtain ⟨i,_,q,k,w⟩ := d
  refine ⟨approxTrans (forgetTwin l.flip) i,p,q,approxTrans k (forgetTwin r),?_⟩
  rintro ⟨h,g⟩
  exact w ⟨Sync.trans ⟨0,l⟩ h,g.trans ⟨0,r.flip⟩⟩

theorem Disagree.swapRight {a b} (d : Disagree x y u v) (l : Twin y a) (r : Twin v b)
    (p : Red a b) : Disagree x a u b := by
  obtain ⟨i,q,_,k,w⟩ := d
  refine ⟨approxTrans i (forgetTwin l),q,p,approxTrans (forgetTwin r.flip) k,?_⟩
  rintro ⟨h,g⟩
  exact w ⟨h.trans ⟨0,l.flip⟩,Sync.trans ⟨0,r⟩ g⟩

theorem Disagree.replaceStep {q : Contraction} (d : Disagree x y u v)
    (e : (x = p.start ∧ u = p.finish) ∨ (y = p.start ∧ v = p.finish))
    (l : Twin p.start q.start) (r : Twin p.finish q.finish) : Persistent q := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (d.swapLeft l r q.red).one (.inl ⟨rfl,rfl⟩)
  exact (d.swapRight l r q.red).one (.inr ⟨rfl,rfl⟩)

theorem Disagree.argOpen (d : Disagree x y u v)
    (e : (x = p.start ∧ u = p.finish) ∨ (y = p.start ∧ v = p.finish))
    (h : Closed (lam p.body)) (l : Twin p.arg a) : ¬ Closed a := by
  intro c
  let q : Contraction := ⟨p.ctx,p.body,a⟩
  have g := d.replaceStep (q := q) e (p.ctx.pair (.app (.refl _ _) l))
    (p.ctx.pair ((Shape.refl _ _).plug l))
  exact g.openResult ((Red.beta p.body a).bdd ⟨h,c⟩)

end RangeH.Marks.Clock
