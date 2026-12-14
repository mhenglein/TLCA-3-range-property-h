import extension.LongColumn

/- Fix the same closed normal operator at both selected positions
   and at the structural intermediate. Only arguments are reduced
   before the comparison. Either time direction suffices. -/
namespace RangeH.Marks.Clock.FixedOperator
open Tm Frontier

def D := lam (ap (v 0) ident)

theorem closed : Closed D := by simp [D,ident,Closed,Bdd]

theorem normal : OneRedex.Normal D := .abs (.app (.var _) (.var _) (.abs (.var _)))

theorem notId : ¬ H D ident := by
  intro h
  obtain ⟨_,e,w⟩ := Guard.splitLam (identityIff.mp h)
  cases e
  obtain ⟨_,_,e,_⟩ := splitNeutral (.var _) w
  cases e

theorem noSend (a) : ¬ Sends 2 (ap D a) := by
  rintro ⟨_,_,_,_,e,r,_⟩
  cases e
  have d : Turn (ap (wk D) (v 0)) (ap (v 0) ident) := .beta _ _
  cases r with
  | next f r =>
    cases d.unique f
    cases r with
    | next t _ => cases t with | more w => cases w

theorem required {a} (s : Sol (ap D a)) : Required (ap D a) := by
  refine ⟨_,_,rfl,notId,?_⟩
  intro h
  have e : Red (ap D bot) (ap bot ident) := .beta _ _
  exact not_sol_bot ((h.eqH.symm.sol s).fwd e).left

def Test (forward : Bool) :=
  ∀ a b z l r, Closed a → Closed b → Closed z →
    Sol (ap D a) → Sol (ap D b) → Sol (ap D z) →
    (if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a)) →
    Red a l → Red b r → Approx l z → Approx z r → H (ap D a) (ap D z)

/- For closed x the arguments A x and B x both reduce to C x.
   The two outer events are D (A x) ↝ (A x) I ↝ D (B x). -/
def A (x : Tm) := lam (ap D (lam (lam (ap (v 0) (ap (v 2) (ap (v 1) x))))))
def B (x : Tm) := lam (lam (ap (v 0) (ap ident (ap (v 1) x))))
def C (x : Tm) := lam (lam (ap (v 0) (ap (v 1) x)))

variable {x y : Tm}

private theorem deeper (h : Closed x) (k) : Bdd k x := by
  simpa using h.mapRen (m := k) (r := id) (by intro i e; omega)

theorem gap (h : Closed x) : Turns 2 (ap D (A x)) (ap D (B x)) := by
  have p := Turn.beta (ap D (lam (lam (ap (v 0) (ap (v 2) (ap (v 1) x)))))) ident
  change Turn _ (ap D (B (sub (up (up (push ident v))) x))) at p
  rw [h.fixed] at p
  exact .next (.beta _ _) (.next p (.nil _))

theorem reduceA (h : Closed x) : Red (A x) (C x) := by
  have p := Red.beta (lam (ap (v 0) (ap (v 2) (ap (v 1) x)))) ident
  change Red _ (lam (ap (v 0) (ap (v 1) (ap ident (sub (up (push ident v)) x))))) at p
  rw [h.fixed] at p
  have d := Red.beta (ap (v 0) ident) (lam (lam (ap (v 0) (ap (v 2) (ap (v 1) x)))))
  exact (d.trans (p.trans (Red.beta (v 0) x).apR.apR.lam)).lam

theorem reduceB (x) : Red (B x) (C x) :=
  (Red.beta (v 0) (ap (v 1) x)).apR.lam.lam

theorem expose (h : Closed x) : Red (ap D (C x)) (lam (ap (v 0) x)) := by
  have p := Red.beta (lam (ap (v 0) (ap (v 1) x))) ident
  change Red _ (lam (ap (v 0) (ap ident (sub (up (push ident v)) x)))) at p
  rw [h.fixed] at p
  exact (Red.beta (ap (v 0) ident) (C x)).trans (p.trans (Red.beta (v 0) x).apR.lam)

theorem recover (h : Closed x) : Red (ap (ap D (C x)) ident) x := by
  have p := Red.beta (ap (v 0) x) ident
  change Red _ (ap ident (sub (push ident v) x)) at p
  rw [h.fixed] at p
  exact (expose h).apL.trans (p.trans (.beta _ _))

private theorem arrange (forward : Bool) (h : Closed x) :
    ∃ a b, Closed a ∧ Closed b ∧ Red a (C x) ∧ Red b (C x) ∧
      (if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a)) := by
  have ca : Closed (A x) := by simp [A,D,ident,Closed,Bdd,deeper h]
  have cb : Closed (B x) := by simp [B,ident,Closed,Bdd,deeper h]
  cases forward with
  | true => exact ⟨_,_,ca,cb,reduceA h,reduceB x,gap h⟩
  | false => exact ⟨_,_,cb,ca,reduceB x,reduceA h,gap h⟩

private theorem mapRed (p : Red x y) : Red (C x) (C y) := p.apR.apR.lam.lam

private theorem mapApprox (p : Approx x y) : Approx (C x) (C y) :=
  .abs (.abs (.app (.var _) (.app (.var _) p)))

private theorem live (h : Closed x) : Sol (ap D (C x)) :=
  Sol.back (.under (.app (.var _ _))) (expose h)

theorem criterion (forward : Bool) : AntisymmetricH ↔ Test forward := by
  constructor
  · intro h a b z l r _ _ _ _ _ _ move p q i j
    have e : H (ap D a) (ap D b) := by
      cases forward with
      | true => exact move.red.eqH
      | false => exact move.red.eqH.symm
    have left : Red (ap D a) (ap D l) := p.apR
    have right : Red (ap D b) (ap D r) := q.apR
    exact left.eqH.trans (intervalCriterion.mp h _ _ _
      (.app (.refl _ _) i) (.app (.refl _ _) j) (left.eqH.symm.trans (e.trans right.eqH)))
  intro test
  apply closedCriterion.mpr
  intro x y cx cy p q
  obtain ⟨l,z,r,u,v,w,i,j⟩ := sandwich p q
  have cz := v.bdd cy
  obtain ⟨a,b,ca,cb,f,g,m⟩ := arrange forward cx
  have c : Closed (C z) := by simp [C,Closed,Bdd,deeper cz]
  have s := test a b (C z) _ _ ca cb c ((live cx).back f.apR) ((live cx).back g.apR)
    (live cz) m (f.trans (mapRed u)) (g.trans (mapRed w)) (mapApprox i) (mapApprox j)
  have first : H (ap D (C x)) (ap D (C z)) := f.apR.eqH.symm.trans s
  exact (recover cx).eqH.symm.trans
    ((first.app (.refl ident)).trans ((recover cz).eqH.trans v.eqH.symm))

end RangeH.Marks.Clock.FixedOperator
