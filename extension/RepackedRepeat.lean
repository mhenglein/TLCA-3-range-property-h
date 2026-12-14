import extension.RepackedBridge

/- One pair of closed inputs supplies both chronological orders
   and every length. No intermediate strictness is assumed in
   the calculus unless antisymmetry actually fails. -/
namespace RangeH.Marks.Clock
open Frontier Tm
namespace RepackedRows

variable {n i : Nat} {x t : Tm}

def Repeats (n : Nat) (x t : Tm) :=
  PureRun n 0 (inputRow n x) id (point n x) ∧
  PureRun n n (inputRow n x) (fun i => n-i) (fun i => point n x (n-i)) ∧
  ¬ H (inputRow n x) (inputRow (n-1) t) ∧
  ∀ i, i < n → Turns i (inputRow (n-1) t) (point (n-1) t i) ∧
    (∃ u, Turn (point (n-1) t i) u) ∧
    Bridge (point n x i) (point (n-1) t i) (point n x (i+1)) ∧
    Bridge (point n x (i+1)) (point (n-1) t i) (point n x i)

theorem Filled.repeats (w : Filled x t) (s : Sol x) (ne : ¬ H x t) (n) :
    Repeats n x t := by
  refine ⟨inputPure s n,inputReverse s n,fun p => ne (inputReflect _ _ p),?_⟩
  intro i lt
  exact ⟨peel (by omega : i ≤ n-1) _,pointEvent ..,w.forward lt,w.backward lt⟩

theorem Repeats.forward (w : Repeats n x t) :
    Crosses n (inputRow n x) id (point n x) := by
  refine ⟨inputRow (n-1) t,id,w.2.2.1,fun _ _ _ _ => Iff.rfl,?_⟩
  intro i l
  obtain ⟨e,d,b,_⟩ := w.2.2.2 i l
  exact ⟨Nat.le_refl _,Nat.le_succ _,_,e,d,b⟩

theorem Repeats.backward (w : Repeats n x t) :
    Crosses n (inputRow n x) (fun i => n-i) (fun i => point n x (n-i)) := by
  refine ⟨inputRow (n-1) t,fun i => n-1-i,w.2.2.1,?_,?_⟩
  · intro i j a b
    change n-1-i < n-1-j ↔ n-i < n-j
    omega
  intro i l
  obtain ⟨e,d,_,b⟩ := w.2.2.2 (n-1-i) (by omega)
  refine ⟨by change n-1-i ≤ n-i; omega,by change n-1-i ≤ n-(i+1); omega,_,e,d,?_⟩
  change Bridge (point n x (n-i)) _ (point n x (n-(i+1)))
  rw [show n-(i+1) = n-1-i by omega]
  rwa [show n-1-i+1 = n-i by omega] at b

theorem pointNormal (n x i) : HasNormal (operatorOf (point n x i)) := by
  have b : OneRedex.Normal base :=
    .abs (.abs (.app (.var _) (.var _) (.app (.var _) (.var _) (.abs (.abs (.var _))))))
  exact ⟨_,iterRed (n-i),b⟩

end RepackedRows

theorem Crosses.tied {n p s x} (d : Crosses n x p s) (w : OrderedRun n x p s) (a : 0 < n) :
    Tied x := by
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,_,l,r⟩,ne⟩ := d.edge w a
  have u := (w.source 0 (Nat.zero_le _)).1.red.eqH
  have v := (w.source 1 a).1.red.eqH
  exact ⟨_,(Below.eq u).trans l.below,r.below.trans (.eq v.symm),
    fun h => ne (u.symm.trans h)⟩

namespace RepackedRows
variable {x t : Tm} {n : Nat}

theorem Repeats.failure (w : Repeats n x t) (i : 0 < n) : ¬ AntisymmetricH := by
  obtain ⟨_,l,r,e⟩ := w.forward.tied w.1.2.1.1 i
  exact fun h => e (h _ _ l r)

theorem uniform : ¬ AntisymmetricH ↔
    ∃ x t, Closed x ∧ Closed t ∧ Sol x ∧ (∀ n, Repeats (n+1) x t) := by
  constructor
  · intro fail
    apply Classical.byContradiction
    intro no
    apply fail
    apply closedCriterion.mpr
    intro x y cx cy l r
    apply Classical.byContradiction
    intro e
    obtain ⟨_,m,_,f,g,h,i,j⟩ := sandwich l r
    have w : Filled x m := ⟨_,_,f,h,i,j⟩
    have s : Sol x := Tied.live ⟨y,l,r,e⟩
    exact no ⟨_,_,cx,g.bdd cy,s,fun _ => w.repeats s (fun d => e (d.trans g.eqH.symm)) _⟩
  rintro ⟨_,_,_,_,_,w⟩
  exact (w 0).failure (Nat.zero_lt_succ _)

theorem fixedLength (i : 0 < n) : ¬ AntisymmetricH ↔
    ∃ x t, Closed x ∧ Closed t ∧ Sol x ∧ Repeats n x t := by
  constructor
  · intro e
    obtain ⟨_,_,c,d,s,w⟩ := uniform.mp e
    cases n with
    | zero => omega
    | succ n => exact ⟨_,_,c,d,s,w n⟩
  rintro ⟨_,_,_,_,_,w⟩
  exact w.failure i

end RepackedRows

end RangeH.Marks.Clock
