import extension.CopyGap

/- Separate sharing from all other changes of syntax. An unrestricted
   substitution can be factored using only expansions, affine contractions
   and the fixed Church-pair duplicator. -/
namespace RangeH.Marks
open Tm Guard Code

inductive Factor : Tm → Tm → Prop where
  | back {a b} : Red b a → Factor a b
  | affine {b x} : uses 0 b ≤ 1 → Factor (ap (lam b) x) (inst b x)
  | copy (a) : Factor (duplicate a) (box a a)
  | abs {a b} : Factor a b → Factor (lam a) (lam b)
  | app {a b x y} : Factor a b → Factor x y → Factor (ap a x) (ap b y)
  | trans {a b c} : Factor a b → Factor b c → Factor a c

variable {a b : Tm}

theorem Factor.refl (a) : Factor a a := .back (.refl _)

theorem Factor.eqH (p : Factor a b) : H a b := by
  induction p with
  | back h => exact h.eqH.symm
  | affine => exact .beta _ _
  | copy => exact (duplicateRed _).eqH
  | abs _ ih => exact .abs ih
  | app _ _ ih ik => exact .app ih ik
  | trans _ _ ih ik => exact .trans ih ik

private theorem unusedRen (b : Tm) {r : Nat → Nat} {k} (h : ∀ i, k ≠ r i) :
    uses k (ren r b) = 0 := by
  induction b generalizing k r with
  | v i => simp [ren,uses,h i]
  | ap f x ih ik => rw [ren,uses,ih h,ik h]
  | lam b ih =>
    rw [ren,uses]
    apply ih
    intro i
    cases i with
    | zero => exact Nat.succ_ne_zero _
    | succ i => exact fun eq => h i (Nat.succ.inj eq)

private theorem unusedWk (b) : uses 0 (wk b) = 0 :=
  unusedRen b (fun _ => Nat.zero_ne_add_one _)

/-- λu v. f u (g v) -/
private def fork (f g : Tm) :=
  lam (lam (ap (ap (wk (wk f)) (v 1)) (ap (wk (wk g)) (v 0))))

private def spread (f g a : Tm) := ap (duplicate a) (fork f g)

private theorem forkOne (f g a) :
    inst (lam (ap (ap (wk (wk f)) (v 1)) (ap (wk (wk g)) (v 0)))) a =
      lam (ap (ap (wk f) (wk a)) (ap (wk g) (v 0))) := by
  simp only [inst,sub,sub_wk,show ∀ f, sub (push a v) (wk f) = f from fun f => inst_wk f a]
  rfl

private theorem forkTwo (f g a) :
    inst (ap (ap (wk f) (wk a)) (ap (wk g) (v 0))) a = ap (ap f a) (ap g a) := by
  simp only [inst,sub,show ∀ f, sub (push a v) (wk f) = f from fun f => inst_wk f a]
  rfl

private theorem spreadRed (f g a) : Red (spread f g a) (ap (ap f a) (ap g a)) := by
  refine ((duplicateRed a).ap (.refl _)).trans ((boxRun _ _ _).trans ?_)
  unfold fork
  refine ((Red.beta _ _).ap (.refl _)).trans ?_
  rw [forkOne]
  refine (Red.beta _ _).trans ?_
  rw [forkTwo]; exact .refl _

private theorem spreadFactor (f g a) : Factor (spread f g a) (ap (ap f a) (ap g a)) := by
  refine (Factor.app (.copy a) (.refl _)).trans ?_
  unfold box
  refine (Factor.affine (by simp [uses,unusedWk])).trans ?_
  change Factor (ap (ap (fork f g) (inst (wk a) _)) (inst (wk a) _)) _
  rw [inst_wk]
  unfold fork
  refine (Factor.app (.affine ?_) (.refl _)).trans ?_
  · have o (t : Tm) : uses 1 (wk (wk t)) = 0 := by
      unfold wk; rw [ren_ren]; exact unusedRen _ (fun i => by dsimp; omega)
    simp [uses,o]
  rw [forkOne]
  refine (Factor.affine (by simp [uses,unusedWk])).trans ?_
  rw [forkTwo]; exact .refl _

private theorem etaBody (f) : Red (ap (wk (lam f)) (v 0)) f := by
  refine (Red.beta _ _).trans ?_
  change Red (inst (ren (inc Nat.succ) f) (v 0)) _
  rw [inst,sub_ren,show (fun i => push (v 0) v (inc Nat.succ i)) = v
      from funext fun i => by cases i <;> rfl,sub_id]
  exact .refl _

private theorem spreadPlug (f g a) :
    inst (spread (wk f) (wk g) (v 0)) a = spread f g a := by
  have t : Closed (lam (box (v 0) (v 0))) :=
    boxBdd (a := v 0) (b := v 0) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  unfold spread duplicate
  rw [inst,sub,sub,t.fixed]
  simp only [fork,sub,sub_wk,show ∀ f, sub (push a v) (wk f) = f from fun f => inst_wk f a]
  rfl

/-- Factor a substitution at an application by copying its argument
    just once and sending one copy to each child. -/
private theorem distribute (f g a) :
    Factor (ap (lam (ap f g)) a) (ap (ap (lam f) a) (ap (lam g) a)) := by
  have h := (spreadRed (wk (lam f)) (wk (lam g)) (v 0)).trans
    ((etaBody f).ap (etaBody g))
  refine (Factor.back (h.lam.ap (.refl a))).trans ((Factor.affine ?_).trans ?_)
  · have o (t : Tm) : uses 2 (wk (wk (wk t))) = 0 := by
      unfold wk; rw [ren_ren,ren_ren]; exact unusedRen _ (fun i => by dsimp; omega)
    simp [spread,duplicate,box,fork,uses,o]; rfl
  rw [spreadPlug]
  exact spreadFactor _ _ _

/-- Swap the first two indices while crossing an abstraction. -/
private def swapTwo : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n+2 => n+2

private theorem swapPlug (b a) : inst (ren swapTwo b) (wk a) = sub (up (push a v)) b := by
  rw [inst,sub_ren]
  congr 1
  funext i
  match i with
  | 0 | 1 | _+2 => rfl

private theorem cross (b a) :
    Factor (ap (lam (lam b)) a) (lam (ap (lam (ren swapTwo b)) (wk a))) := by
  let u := lam (ren swapTwo b)
  have h : Red (ap (ren (inc Nat.succ) u) (v 1)) b := by
    unfold u
    rw [ren]
    refine (Red.beta _ _).trans ?_
    rw [inst,ren_ren,sub_ren,show
        (fun i => push (v 1) v (inc (inc Nat.succ) (swapTwo i))) = v from ?_,sub_id]
    · exact .refl _
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  refine (Factor.back (h.lam.lam.ap (.refl a))).trans ((Factor.affine ?_).trans ?_)
  · have k : uses 1 (ren (inc Nat.succ) u) = 0 := by
      apply unusedRen
      intro i
      cases i <;> simp [inc]
    simp [uses,k]
  rw [inst,sub,sub,sub_ren,show (fun i => up (push a v) (inc Nat.succ i)) = v from
        funext fun i => by cases i <;> rfl,sub_id]
  exact .refl _

private theorem weightRen (b r) : weight (ren r b) = weight b := by
  induction b generalizing r with
  | v => rfl
  | lam _ ih => rw [ren,weight,weight,ih]
  | ap _ _ ih ik => rw [ren,weight,weight,ih,ik]

theorem Factor.beta (b a) : Factor (ap (lam b) a) (inst b a) := by
  have aux (n) (b a) (h : weight b ≤ n) : Factor (ap (lam b) a) (inst b a) := by
    induction n using Nat.strongRecOn generalizing b a with
    | ind n ih =>
      cases b with
      | v i => exact .affine (by simp [uses]; split <;> omega)
      | ap f g =>
        rw [weight] at h
        exact (distribute f g a).trans (.app
          (ih (weight f) (by omega) f a (Nat.le_refl _))
          (ih (weight g) (by omega) g a (Nat.le_refl _)))
      | lam b =>
        rw [weight] at h
        have e := ih (weight b) (by omega) (ren swapTwo b) (wk a) (by rw [weightRen]; exact Nat.le_refl _)
        rw [swapPlug] at e
        exact (cross b a).trans (.abs e)
  exact aux _ b a (Nat.le_refl _)

theorem Factor.ofRed (p : Red a b) : Factor a b := by
  replace p := red_iff_beta.mp p
  induction p with
  | refl => exact .refl _
  | beta => exact .beta _ _
  | abs _ ih => exact .abs ih
  | left _ _ ih => exact .app ih (.refl _)
  | right _ _ ih => exact .app (.refl _) ih
  | trans _ _ ih ik => exact .trans ih ik

end RangeH.Marks
