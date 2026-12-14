import extension.RepackedPure

/- Store a structural interval inside an arbitrary number of
   repacked calls. Each edge loses a wrapper on one side and
   an argument expansion on the other. -/
namespace RangeH.Marks.Clock
open Tm Frontier
namespace RepackedRows

variable {x y t : Tm} {n i : Nat}

theorem iterDrop (n) : Red (iter (n+1)) (iter n) := by
  induction n with
  | zero => exact iterRed 1
  | succ n ih => exact (ih.mapRen Nat.succ).apL.lam

theorem trailMap (p : Red x y) (i) : Red (trail i x) (trail i y) := by
  induction i with
  | zero => exact p
  | succ i ih => exact (ih.mapRen Nat.succ).apL.lam

theorem trailApprox (p : Approx x y) (i) : Approx (trail i x) (trail i y) := by
  induction i with
  | zero => exact p
  | succ i ih => exact .abs (.app (ih.mapRen Nat.succ) (.refl _ _))

private theorem assemble {f g h u v c F G : Tm}
    (i : Red F f) (j : Red G f) (l : Red g u) (r : Red h v)
    (p : Approx u c) (q : Approx c v) :
    Bridge (ap F g) (ap f c) (ap G h) := by
  refine ⟨_,_,i.ap l,?_,j.ap r,?_,.app (.refl _ _) p,.app (.refl _ _) q,
    Parts.apps.mpr ⟨.eq i.eqH,(Below.eq l.eqH).trans (toBelow p)⟩,
    Parts.apps.mpr ⟨.eq j.eqH.symm,(toBelow q).trans (.eq r.eqH.symm)⟩⟩
  · rintro _ _ z; cases z; exact ⟨_,_,rfl,i,l⟩
  rintro _ _ z; cases z; exact ⟨_,_,rfl,j,r⟩

def Filled (x t : Tm) :=
  ∃ b a, Red x b ∧ Red x a ∧ Approx b t ∧ Approx t a

theorem Filled.forward (w : Filled x t) (k : i < n) :
    Bridge (point n x i) (point (n-1) t i) (point n x (i+1)) := by
  obtain ⟨_,_,l,r,p,q⟩ := w
  rw [point,point,point,show n-(i+1) = n-1-i by omega,
    show n-i = n-1-i+1 by omega]
  exact assemble (iterDrop _) (.refl _) (trailMap (boxRed l) _)
    ((trailDrop _ _).trans (trailMap (boxRed r) _))
    (trailApprox (boxApprox p) i) (trailApprox (boxApprox q) i)

theorem Filled.backward (w : Filled x t) (k : i < n) :
    Bridge (point n x (i+1)) (point (n-1) t i) (point n x i) := by
  obtain ⟨_,_,l,r,p,q⟩ := w
  rw [point,point,point,show n-(i+1) = n-1-i by omega,
    show n-i = n-1-i+1 by omega]
  exact assemble (.refl _) (iterDrop _)
    ((trailDrop _ _).trans (trailMap (boxRed l) _)) (trailMap (boxRed r) _)
    (trailApprox (boxApprox p) i) (trailApprox (boxApprox q) i)

theorem inputReflect (n m) (p : H (inputRow n x) (inputRow m y)) : H x y :=
  (decode n x).eqH.symm.trans ((p.app (.refl _)).trans (decode m y).eqH)

end RepackedRows

end RangeH.Marks.Clock
