import extension.CallIntervals
import extension.RecurrentLimit

/- Normality propagates up a column. If the first k operators
   do not all lack a normal form, the next k argument intervals
   must all be nontrivial, even beyond the first solvable argument. -/
namespace RangeH.Marks.Clock
open Frontier Tm

variable {x y : Tm} {k : Nat} {p : Nat → Nat} {s : Nat → Tm}

theorem Parts.arguments (e : Parts x y) : Below (argumentOf x) (argumentOf y) := by
  obtain ⟨_,_,_,_,rfl,rfl,_,a⟩ := e
  exact a

theorem HasNormal.above (h : HasNormal x) (l : Below x y) : HasNormal y := by
  obtain ⟨_,e,n⟩ := h
  exact ⟨_,redNormalAbove e n l,n⟩

theorem HasNormal.flat (h : HasNormal x) (y) : OneClass x y := by
  obtain ⟨_,r,n⟩ := h
  exact oneClassOfNormal r n

def OpenColumn (k : Nat) (s : Nat → Tm) :=
  (∀ i, i < k → Sol (operatorOf (s i)) ∧ ¬ HasNormal (operatorOf (s i))) ∨
  (∀ i, k < i → i ≤ k+k → Sol (argumentOf (s i)) ∧ ¬ HasNormal (argumentOf (s i)) ∧
    ¬ OneClass (argumentOf (s i)) (argumentOf (s (i+1))))

theorem Crosses.column (d : Crosses (k+k+1) x p s) (w : OrderedRun (k+k+1) x p s)
    (live : Sol x) : OpenColumn k s := by
  by_cases all : ∀ i, i < k → ¬ HasNormal (operatorOf (s i))
  · left
    intro i lt
    obtain ⟨e,_,a⟩ := w.source i (by omega)
    refine ⟨?_,all i lt⟩
    obtain ⟨_,_,z⟩ := a.source
    rw [z] at e ⊢
    exact (live.fwd e.red).left
  right
  have ops (i) (j : k ≤ i) (l : i ≤ k+k) : HasNormal (operatorOf (s i)) := by
    apply Classical.byContradiction
    intro a
    exact all (fun m n f => a (f.above (w.ordered m i (by omega) (by omega)).operators))
  have varies (i) (j : k ≤ i) (l : i ≤ k+k) :
      ¬ OneClass (argumentOf (s i)) (argumentOf (s (i+1))) :=
    fun h => d.changes w (i := i) (by omega) ⟨(ops i j l).flat _,h⟩
  intro i j l
  have change := varies i (by omega) l
  refine ⟨?_,fun e => change (e.flat _),change⟩
  apply Classical.byContradiction
  intro dead
  apply varies (i-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
  intro t _ q
  exact .uns (fun h => dead (belowSol (w.ordered (i-1) i (by omega) (by omega)).arguments h))
    (fun h => dead (belowSol q h))

theorem Tied.column (h : Tied x) (k : Nat) :
    ∃ u p s l, Inside x u ∧ Tied u ∧ PureRun (k+k+1) l u p s ∧ OpenColumn k s := by
  obtain ⟨_,_,_,_,i,t,d,w⟩ := h.crosses (Nat.zero_lt_succ (k+k))
  exact ⟨_,_,_,_,i,t,w,d.column w.2.1.1 t.live⟩

namespace RepackedRows

theorem entryFlat (n i) (y : Tm) : FlatParts (entry n i) y := by
  have b : OneRedex.Normal base :=
    .abs (.abs (.app (.var _) (.var _) (.app (.var _) (.var _) (.abs (.abs (.var _))))))
  have h := (trailH (n+1) i).symm
  have p := redNormalAbove (normalizes (n+1)) normal (.eq h)
  exact ⟨oneClassOfNormal (iterRed (n-i)) b,oneClassOfNormal p normal⟩

theorem noCrossing {n} (l : k ≤ n) (a : 0 < k) : ¬ Crosses k (row n) id (entry n) :=
  fun d => d.changes (proper l).1 a (entryFlat ..)

theorem repeated {u} (r : Red stream u) (k) : Inside u (row (k+1)) ∧
    PureRun (k+1) 0 (row (k+1)) id (entry (k+1)) ∧ ¬ Crosses (k+1) (row (k+1)) id (entry (k+1)) :=
  ⟨(regenerate r).extend (enters _),selection (Nat.le_refl _),
    noCrossing (Nat.le_refl _) (Nat.zero_lt_succ _)⟩

end RepackedRows

end RangeH.Marks.Clock
