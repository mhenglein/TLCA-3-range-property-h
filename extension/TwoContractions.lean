import extension.DecodeBeta

/- Simulate every beta reduction in two phases. First each contractum
   is a lambda. Then remove redundant wrappers in one parallel step. -/
namespace RangeH.Marks.Wrap
open Tm Frontier

inductive Grow : Tm → Tm → Prop where
  | refl (x) : Grow x x
  | trans {x y z} : Grow x y → Grow y z → Grow x z
  | abs {x y} : Grow x y → Grow (lam x) (lam y)
  | app {f g x y} : Grow f g → Grow x y → Grow (ap f x) (ap g y)
  | openFn (t) : Grow (eta (lam (eta t))) (lam (eta t))
  | give (b a) : Grow (ap (lam (eta b)) (eta a)) (inst (eta b) (eta a))

/-- A single parallel step removing an extra wrapper at each selected
    node. The argument in every contracted redex is a fresh variable. -/
inductive Trim : Tm → Tm → Prop where
  | var (i) : Trim (v i) (v i)
  | abs {x y} : Trim x y → Trim (lam x) (lam y)
  | app {f g x y} : Trim f g → Trim x y → Trim (ap f x) (ap g y)
  | drop {x y} : Trim (eta x) (eta y) → Trim (eta (eta x)) (eta y)

def Path (x y : Tm) := ∃ t, Grow x t ∧ Trim t y

variable {x y z t u a b : Tm} {s r : Env}

theorem openFn (b) : Red (eta (lam b)) (lam b) := by
  have k := Red.beta (ren (inc Nat.succ) b) (v 0)
  rw [freshArg] at k
  exact k.lam

theorem Grow.red (p : Grow x y) : Red x y := by
  induction p with
  | refl => exact .refl _
  | trans _ _ i j => exact i.trans j
  | abs _ i => exact i.lam
  | app _ _ i j => exact i.ap j
  | openFn => exact Wrap.openFn _
  | give => exact .beta _ _

theorem Grow.rename (p : Grow x y) (r) : Grow (ren r x) (ren r y) := by
  induction p generalizing r with
  | refl => exact .refl _
  | trans _ _ i j => exact (i _).trans (j _)
  | abs _ i => exact .abs (i _)
  | app _ _ i j => exact .app (i _) (j _)
  | openFn => simp only [etaRen,ren]; exact .openFn _
  | give =>
    simp only [ren,ren_inst,etaRen]
    exact .give _ _

theorem Grow.map (p : Grow x y) : Grow (eta x) (eta y) :=
  .abs (.app (p.rename _) (.refl _))

theorem Trim.rename (p : Trim x y) (r) : Trim (ren r x) (ren r y) := by
  induction p generalizing r with
  | var => exact .var _
  | abs _ i => exact .abs (i _)
  | app _ _ i j => exact .app (i _) (j _)
  | drop _ i =>
    have e := i r
    simp only [etaRen] at e ⊢
    exact .drop e

theorem Trim.map (p : Trim x y) : Trim (eta x) (eta y) :=
  .abs (.app (p.rename _) (.var _))

theorem Trim.par (p : Trim x y) : Par x y := by
  have strip {b d} (e : Par (lam b) (lam d)) : Par (eta (lam b)) (lam d) := by
    cases e with | lam e =>
    have h := Par.beta (e.mapRen (inc Nat.succ)) (Par.var 0)
    rw [freshArg] at h
    exact .lam h
  induction p with
  | var => exact .var _
  | abs _ i => exact .lam i
  | app _ _ i j => exact .ap i j
  | drop _ i => exact strip i

theorem Path.red (p : Path x y) : Red x y := by
  obtain ⟨_,g,h⟩ := p
  exact g.red.trans h.par.red

end RangeH.Marks.Wrap
