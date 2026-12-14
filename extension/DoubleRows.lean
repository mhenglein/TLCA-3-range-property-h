import extension.DoubleInput

/- The same normal operator is selected at every second position.
   A single pair of closed terms supplies all lengths and both orders. -/
namespace RangeH.Marks.Clock.DoubleRows
open Tm Frontier FixedOperator

variable {n i : Nat} {x t y a b c : Tm}

def feed : Nat → Tm → Tm
  | 0, t => t
  | i+1, t => ap ident (feed i t)

def arg (n : Nat) (x : Tm) (i : Nat) := arm (n-i) (feed i x)
def atCall (n : Nat) (x : Tm) (i : Nat) := ap D (arg n x i)

theorem dropArm (n x) : Red (arm (n+1) x) (arm n x) := by
  induction n generalizing x with
  | zero => exact shrink 1 x
  | succ n h => exact (h _).apR.lam

private theorem armRed (h : Red x y) (n) : Red (arm n x) (arm n y) := by
  induction n generalizing x y with
  | zero => exact ((h.mapRen Nat.succ).mapRen Nat.succ).apR.apR.lam.lam
  | succ n ih => exact (ih (h.mapRen Nat.succ).apR).apR.lam

private theorem armApprox (h : Approx x y) (n) : Approx (arm n x) (arm n y) := by
  induction n generalizing x y with
  | zero => exact .abs (.abs (.app (.var _) (.app (.var _) ((h.mapRen Nat.succ).mapRen Nat.succ))))
  | succ n ih => exact .abs (.app (.refl _ _) (ih (.app (.var _) (h.mapRen Nat.succ))))

private theorem feedRed (h : Red x y) (i) : Red (feed i x) (feed i y) := by
  induction i with
  | zero => exact h
  | succ _ ih => exact ih.apR

private theorem feedApprox (h : Approx x y) (i) : Approx (feed i x) (feed i y) := by
  induction i with
  | zero => exact h
  | succ _ ih => exact .app (.refl _ _) ih

theorem nextCall (lt : i < n) (x) : Turns 2 (atCall n x i) (atCall n x (i+1)) := by
  unfold atCall arg
  rw [show n-i = n-(i+1)+1 by omega]
  exact step _ _

private theorem moreTwo {k} (p : Turns k a b) (q : Turns 2 b c) :
    Turns (k+2) a c := by
  induction p with
  | nil => exact q
  | next h _ ih => exact .next h (ih q)

theorem visit (le : i ≤ n) (x) : Turns (2*i) (call n x) (atCall n x i) := by
  induction i with
  | zero => exact .nil _
  | succ i ih =>
    rw [Nat.mul_succ]
    exact moreTwo (ih (by omega)) (nextCall le x)

theorem requiredCall (n x i) : Required (atCall n x i) :=
  required (live _ _)

def Between (a t b : Tm) := ∃ l r, Red a l ∧ Red b r ∧ Approx l t ∧ Approx t r

private theorem liftInterval (w : RepackedRows.Filled x t) (u : Red a (arg (n-1) x i))
    (v : Red b (arg (n-1) x i)) : Between a (arg (n-1) t i) b := by
  obtain ⟨_,_,l,r,p,q⟩ := w
  exact ⟨_,_,u.trans (armRed (feedRed l i) _),v.trans (armRed (feedRed r i) _),
    armApprox (feedApprox p i) _,armApprox (feedApprox q i) _⟩

def Both (n : Nat) (x t : Tm) :=
  ¬ H (call n x) (call (n-1) t) ∧
  ∀ i, i < n → Between (arg n x i) (arg (n-1) t i) (arg n x (i+1)) ∧
    Between (arg n x (i+1)) (arg (n-1) t i) (arg n x i)

theorem repeated (w : RepackedRows.Filled x t) (e : ¬ H x t) (n) : Both n x t := by
  refine ⟨fun h => e ((decode n x).eqH.symm.trans
    ((h.app (.refl ident)).trans (decode _ t).eqH)),?_⟩
  intro i lt
  have u : Red (arg n x i) (arg (n-1) x i) := by
    unfold arg
    rw [show n-i = n-1-i+1 by omega]
    exact dropArm _ _
  have v : Red (arg n x (i+1)) (arg (n-1) x i) := by
    unfold arg
    rw [show n-(i+1) = n-1-i by omega]
    exact armRed (.beta (Tm.v 0) _) _
  exact ⟨liftInterval w u v,liftInterval w v u⟩

theorem Both.tied (w : Both n x t) (pos : 0 < n) : Tied x := by
  obtain ⟨_,_,u,v,l,r⟩ := (w.2 0 pos).1
  have a : Below (call n x) (call (n-1) t) :=
    (Below.eq u.apR.eqH).trans (toBelow (.app (.refl _ _) l))
  have b : Below (call (n-1) t) (call n x) :=
    (toBelow (.app (.refl _ _) r)).trans
      (.eq (v.apR.eqH.symm.trans (nextCall (i := 0) pos x).red.eqH.symm))
  have d := (decode n x).eqH
  have k := (decode (n-1) t).eqH
  refine ⟨t,(Below.eq d.symm).trans ((a.app (.refl ident)).trans (.eq k)),
    (Below.eq k.symm).trans ((b.app (.refl ident)).trans (.eq d)),?_⟩
  intro h
  have g : H (arm 0 x) (arm 0 t) :=
    .abs (.abs (.app (.refl _) (.app (.refl _) ((h.mapRen Nat.succ).mapRen Nat.succ))))
  exact w.1 (.app (.refl _) ((shrink n x).eqH.trans (g.trans (shrink _ t).eqH.symm)))

theorem atInput (pos : 0 < n) (x) : Tied x ↔ ∃ t, Both n x t := by
  constructor
  · rintro ⟨_,l,r,e⟩
    obtain ⟨_,_,_,f,g,w,i,j⟩ := sandwich l r
    exact ⟨_,repeated ⟨_,_,f,w,i,j⟩ (fun h => e (h.trans g.eqH.symm)) _⟩
  rintro ⟨_,w⟩
  exact w.tied pos

theorem allLengths : ¬ AntisymmetricH ↔
    ∃ x t, Closed x ∧ Closed t ∧ ∀ n, Both (n+1) x t := by
  constructor
  · intro fail
    apply Classical.byContradiction
    intro no
    apply fail
    apply closedCriterion.mpr
    intro x y cx cy l r
    apply Classical.byContradiction
    intro e
    obtain ⟨_,_,_,f,g,w,i,j⟩ := sandwich l r
    exact no ⟨_,_,cx,g.bdd cy,fun _ => repeated ⟨_,_,f,w,i,j⟩
      (fun h => e (h.trans g.eqH.symm)) _⟩
  rintro ⟨_,_,_,_,w⟩
  obtain ⟨_,l,r,e⟩ := (w 0).tied (Nat.zero_lt_succ 0)
  exact fun h => e (h _ _ l r)

end RangeH.Marks.Clock.DoubleRows
