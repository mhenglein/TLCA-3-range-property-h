import extension.OneRedex
import extension.Preorders

/- Two fixed projections suffice at each exact size from three on.
   Reindexing by the input preserves the whole range, including
   the responses on inputs that are not selectors. -/
namespace RangeH.Marks.OneRedex
open Tm Guard Code Frontier

variable {f x y : Tm} {n : Nat}

def reindex (f x y) := lam (ap f (ap (ap (v 0) x) y))

private theorem reindexClosed (cf : Closed f) (cx : Closed x) (cy : Closed y) :
    Closed (reindex f x y) :=
  ⟨embed cf 1,⟨Nat.zero_lt_succ _,embed cx 1⟩,embed cy 1⟩

theorem reindexRun (cf : Closed f) (cx : Closed x) (cy : Closed y) (u) :
    Red (ap (source (reindex f x y)) u) (ap f (ap (ap u x) y)) := by
  refine ((represents (reindexClosed cf cx cy)).ap (.refl _)).trans ((Red.beta _ _).trans ?_)
  rw [inst,sub,cf.fixed,sub,cy.fixed,sub,cx.fixed]; exact .refl _

theorem reindexExact (p : ExactRange f n) (cx : Closed x) (cy : Closed y) :
    ExactRange (source (reindex f x y)) n := by
  obtain ⟨cf,w,hit,sep,all⟩ := p
  refine ⟨sourceClosed (reindexClosed cf cx cy),w,?_,sep,?_⟩
  · intro i
    obtain ⟨z,cz,e⟩ := hit i
    have choose : Red (ap (ap (lam (lam z)) x) y) z := by
      refine (((Red.beta _ _).ap (.refl _)).trans ?_)
      rw [inst,sub,cz.fixed]
      refine (Red.beta _ _).trans ?_
      rw [inst,cz.fixed]
      exact .refl _
    exact ⟨lam (lam z),embed cz 2,((reindexRun cf cx cy _).trans ((Red.refl _).ap choose)).eqH.trans e⟩
  intro u cu
  obtain ⟨i,e⟩ := all (ap (ap u x) y) ⟨⟨cu,cx⟩,cy⟩
  exact ⟨i,(reindexRun cf cx cy u).eqH.trans e⟩

theorem probePrunings (i) {u} (p : Closed f)
    (q : Approx u (ap (source f) (pick i))) (z : Sol u) :
    u = ap (source f) (pick i) ∨ Twin u (ap (source f) bot) := by
  have h : Simple (pick i) := by
    cases i <;> exact simpleAbs (simpleAbs (simpleVar _))
  exact simplePrunings p h q z

/-- The input projections are independent of both size and program.
    The tested programs have just a root redex. -/
theorem probeCriterion (n) (hn : 3 ≤ n) : AntisymmetricH ↔
    ∀ t, Closed t → ExactRange (source t) n →
      Below (ap (source t) (pick false)) (ap (source t) (pick true)) →
      Below (ap (source t) (pick true)) (ap (source t) (pick false)) →
      H (ap (source t) (pick false)) (ap (source t) (pick true)) := by
  constructor
  · exact fun h _ _ _ => h _ _
  intro h
  apply (sizeCriterion n hn).mpr
  intro f p x y cx cy l r
  have a := ((reindexRun p.1 cx cy _).trans ((Red.refl _).ap (chooseL x y))).eqH
  have b := ((reindexRun p.1 cx cy _).trans ((Red.refl _).ap (chooseR x y))).eqH
  exact a.symm.trans ((h _ (reindexClosed p.1 cx cy) (reindexExact p cx cy)
    ((Below.congr a b).mpr l) ((Below.congr b a).mpr r)).trans b)

end RangeH.Marks.OneRedex
