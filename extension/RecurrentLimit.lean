import extension.RecurrentSeed
import extension.RepackedSelection
import extension.PureBounds

/- Unbounded selections may persist after every finite reduction.
   Nevertheless the remaining pending size is cofinally bounded,
   because each side branch can be normalized separately. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard

private theorem normalStill {x y} (h : OneRedex.Normal x) (p : Turn x y) : False := by
  induction p with
  | beta => cases h with | app n => cases n
  | more _ _ ih _ => cases h with | app _ k _ => exact ih k

theorem normalBound {x} (h : OneRedex.Normal x) : PureBound x := by
  have all {y} (i : Inside x y) : OneRedex.Normal y := by
    induction i with
    | refl => exact h
    | left _ ih => cases ih with | app _ a _ => exact a
    | right _ ih => cases ih with | app _ _ b => exact b
    | under _ ih => cases ih with | abs b => exact b
    | next _ p ih => exact (normalStill ih p).elim
  refine ⟨1,by decide,?_⟩
  intro u i _ p s l w
  obtain ⟨t,_,e⟩ := w.2.1.1.source 0 (Nat.zero_le _)
  exact normalStill (all (t.inside i)) e

namespace RepackedRows

theorem changes : Closed (call 0) ∧ Red (call 0) nf ∧ ¬ PureBound (call 0) ∧ PureBound nf :=
  ⟨callClosed _,normalizes _,noBound,normalBound normal⟩

theorem allReducts {u} (r : Red stream u) (k : Nat) : HasPure k u :=
  ⟨_,_,_,_,(regenerate r).extend (enters k),rowLive _,selection (Nat.le_refl _)⟩

theorem persists {u} (r : Red stream u) : ¬ PureBound u := by
  rintro ⟨k,_,b⟩
  obtain ⟨_,_,_,_,i,h,w⟩ := allReducts r k
  exact b _ i h _ _ _ w

def stages : Nat → Tm
  | 0 => stream
  | n+1 => Guard.raw (stages n) nf

theorem develop : Red (pass stream) (Guard.raw stream nf) := by
  have p : Red (pass stream) (Guard.raw stream (call 0)) := .beta _ _
  exact p.trans (normalizes _).apR.lam

theorem developAll (n) : Red (passes n stream) (stages n) := by
  have rawSteps (m x) : passes m (Guard.raw x nf) = Guard.raw (passes m x) nf := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih => exact ih (pass x)
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have p := passesMono develop n
    rw [rawSteps] at p
    exact p.trans ih.apR.apL.lam

theorem staysSmall (n) : pendingSize (stages n) = pendingSize stream := by
  have neu (x) : Neutral (ap (v 0) x) := .app (.var _)
  have s : pendingSize ident = 0 := by rw [ident,pendingSize,pendingSize]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stages]
    simp [Guard.raw,nf,pendingSize,neu,s,Neutral.var 0,ih]

theorem streamFree : ¬ Tied stream := by
  rintro ⟨_,l,r,e⟩
  apply e
  apply pendingCriterion l r (.refl _) (pendingSize stream)
  intro t h
  obtain ⟨n,d⟩ := h.cofinal
  exact ⟨_,d.trans (developAll n),Nat.le_of_eq (staysSmall n)⟩

theorem persistentExample : Closed stream ∧ ¬ Tied stream ∧
    ∀ u, Red stream u → (¬ PureBound u) ∧ (¬ SentBound u) ∧ ¬ OneRedex.Normal u :=
  ⟨streamClosed,streamFree,fun _ r =>
    ⟨persists r,fun h => persists r h.pure,fun h => persists r (normalBound h)⟩⟩

end RepackedRows

end RangeH.Marks.Clock
