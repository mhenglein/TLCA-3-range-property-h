import RangeH.Development
import RangeH.Delay
namespace RangeH.Code
open Tm Guard

theorem padProg : C num pad := by
  apply simpleNat pad (padClosed 0)
  intro I u n _ h
  refine ((C.lit (pickClosed false)).app h).post ?_
  intro i
  have p := Red.beta (lam (v 1)) (pad (n i))
  change Red _ (lam (wk (pad (n i)))) at p
  rw [wk,(padClosed _).weak] at p
  exact p

theorem padCode : C num (fun k => tm (pad k)) := by
  apply simpleNat _ (tmClosed ident)
  intro I u n _ h; exact h.abs

theorem manySnoc (a n t) : many a (n+1) t = ap (many a n t) a := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact ih (ap t a)

theorem manyProg {a} (h : Closed a) :
    C (fun x : Tm × Nat => box x.1 (num x.2)) (fun x => many a x.2 x.1) := by
  apply natProgram id (fun t n => many a n t) (C.arg id)
  intro I u t n ht _ ih
  simp only [manySnoc]
  exact (ih t ht).app (C.lit h)

theorem manyCode (a) :
    C (fun x : Tm × Nat => box (tm x.1) (num x.2)) (fun x => tm (many a x.2 x.1)) := by
  apply natProgram tm (fun t n => tm (many a n t)) (C.arg tm)
  intro I u t n ht _ ih
  simp only [manySnoc]
  exact (ih t ht).node (C.lit (tmClosed _))

theorem blockProg : C (fun x : Nat × Tm => box (num x.1) x.2) (fun x => block x.1 x.2) := by
  have a := C.arg (fun x : Nat × Tm => box (num x.1) x.2)
  have b := a.snd.app (a.fst.thenC (padProg.change Prod.fst))
  have g := (manyProg co).pull (fun x : Nat × Tm => (ap x.2 (pad x.1),x.1)) (b.duo a.fst)
  exact (manyProg ci).pull (fun x : Nat × Tm => (many bot x.1 (ap x.2 (pad x.1)),x.1))
    (g.duo a.fst)

theorem blockCode : C (fun x : Nat × Tm => box (num x.1) (tm x.2))
    (fun x => tm (block x.1 x.2)) := by
  have a := C.arg (fun x : Nat × Tm => box (num x.1) (tm x.2))
  have b := a.snd.node (a.fst.thenC (padCode.change Prod.fst))
  have g := (manyCode bot).pull (fun x : Nat × Tm => (ap x.2 (pad x.1),x.1)) (b.duo a.fst)
  exact (manyCode ident).pull (fun x : Nat × Tm => (many bot x.1 (ap x.2 (pad x.1)),x.1))
    (g.duo a.fst)

/-- β implementation acting on the unquoted payload. -/
theorem actionProgram : ∃ q, Closed q ∧ ∀ k x, Red (ap (ap q (num k)) x) (block k x) := by
  obtain ⟨p,c,h⟩ := blockProg
  let b := ap p (box (v 1) (v 0))
  refine ⟨lam (lam b),?_,?_⟩
  · exact ⟨embed c 2,boxBdd (a := v 1) (b := v 0) (by simp [Bdd]) (by simp [Bdd])⟩
  intro k x
  refine ((Red.beta (lam b) (num k)).ap (.refl x)).trans ?_
  rw [inst,sub]
  refine (Red.beta _ x).trans ?_
  unfold b inst
  rw [sub,c.fixed,boxSub]
  change Red (sub (push x v) (ap p (box (wk (num k)) (v 0)))) _
  rw [sub,c.fixed,boxSub]
  change Red (ap p (box (inst (wk (num k)) x) x)) _
  rw [inst_wk]
  exact h (k,x)

/-- The unbounded search returns a pair. Projection of either field is
strict in the search, which is essential when the challenge diverges. -/
structure Scanner where
  run : Tm
  closed : Closed run
  success : ∀ t k, Found t k →
    Red (ap (ap run (tm t)) (pick false)) (num k) ∧
    ∀ x, Red (ap (ap (ap run (tm t)) (pick true)) x) (block k x)
  failure : ∀ t, ¬ Sol t → ¬ Sol (ap run (tm t))

def answer (q : Tm) (k) := box (num k) (ap q (num k))

def step (q r t : Tm) : Tm :=
  ap (ap (pick (headB t)) (ap r (tm (pass t)))) (answer q (weight t))

theorem stepProg {q} (c : Closed q) :
    C (fun x : Tm × Tm => box x.1 (tm x.2)) (fun x => step q x.1 x.2) := by
  have p := C.arg (fun x : Tm × Tm => box x.1 (tm x.2))
  have h := headProg.pull (fun x : Tm × Tm => x.2) p.snd
  have w := weightProg.pull (fun x : Tm × Tm => x.2) p.snd
  have a := p.fst.app (passProg.pull (fun x : Tm × Tm => x.2) p.snd)
  exact (h.app a).app (w.duo ((C.lit c).app w))

theorem scanner : Nonempty Scanner := by
  obtain ⟨q,c,b⟩ := actionProgram
  obtain ⟨p,d,h⟩ := stepProg c
  have cont (t) (n : ¬ Hnf t) :
      Red (ap (inst (recBody p) (lam (recBody p))) (tm t)) (ap (loop p) (tm (pass t))) := by
    refine (unroll d _).trans ((h (loop p,t)).trans ?_)
    change Red (step q (loop p) t) _
    have e : headB t = false := by
      cases ht : headB t with
      | false => rfl
      | true => exact (n (headB_spec.mp ht)).elim
    rw [step,e]; exact chooseL _ _
  have hit {t k} (ok : Found t k) : Red (ap (loop p) (tm t)) (answer q k) := by
    induction ok with
    | @here t hnf =>
      refine (loopRed d _).trans ((h (loop p,t)).trans ?_)
      change Red (step q (loop p) t) _
      rw [step,headB_spec.mpr hnf]
      exact chooseR _ _
    | @later t k n _ ih =>
      exact ((Red.beta _ _).ap (.refl _)).trans ((cont t n).trans ih)
  refine ⟨loop p,loopClosed d,?_,?_⟩
  · intro t k f
    constructor
    · exact ((hit f).ap (.refl _)).trans (projL _ _)
    · intro x
      exact ((((hit f).ap (.refl _)).trans (projR _ _)).ap (.refl x)).trans (b k x)
  · intro t n
    apply endless (fun t => ¬ Sol t) (fun t => ap (loop p) (tm t)) pass
      (fun _ g j => g ((solPass _).mp j)) _ t n
    intro a u
    exact ⟨recBody p,lam (recBody p),[tm a],rfl,cont a (fun j => u j.sol)⟩

end RangeH.Code
