import RangeH.Path
namespace RangeH
open Tm

/-- Ordinary finite β contraction in arbitrary contexts. -/
inductive BetaStar : Tm → Tm → Prop where
  | refl (a) : BetaStar a a
  | beta (b x) : BetaStar (ap (lam b) x) (inst b x)
  | abs {b c} : BetaStar b c → BetaStar (lam b) (lam c)
  | left {a b} (x) : BetaStar a b → BetaStar (ap a x) (ap b x)
  | right {a b} (x) : BetaStar a b → BetaStar (ap x a) (ap x b)
  | trans {a b c} : BetaStar a b → BetaStar b c → BetaStar a c

theorem Par.ordinary {a b} (p : Par a b) : BetaStar a b := by
  induction p with
  | var => exact .refl _
  | ap _ _ h k => exact .trans (.left _ h) (.right _ k)
  | lam _ h => exact .abs h
  | beta _ _ h k => exact .trans (.left _ (.abs h)) (.trans (.right _ k) (.beta _ _))

theorem red_iff_beta {a b} : Red a b ↔ BetaStar a b := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | step p _ ih => exact .trans p.ordinary ih
  · intro h
    induction h with
    | refl => exact .refl _
    | beta => exact .beta _ _
    | abs _ ih => exact .lam ih
    | left _ _ ih => exact .ap ih (.refl _)
    | right _ _ ih => exact .ap (.refl _) ih
    | trans _ _ h g => exact .trans h g

def Unsolvable (x : Tm) := ¬ ∃ y, BetaStar x y ∧ Hnf y

theorem uns_iff (x) : Unsolvable x ↔ ¬ Sol x := by
  simp only [Unsolvable,sol_iff_hnf,red_iff_beta]

/-- The comparison class used to specify the least theory. -/
structure Sensible (R : Tm → Tm → Prop) : Prop where
  refl : ∀ x, R x x
  symm : ∀ {x y}, R x y → R y x
  trans : ∀ {x y z}, R x y → R y z → R x z
  app : ∀ {f g x y}, R f g → R x y → R (ap f x) (ap g y)
  abs : ∀ {x y}, R x y → R (lam x) (lam y)
  beta : ∀ b x, R (ap (lam b) x) (inst b x)
  equate : ∀ {x y}, Unsolvable x → Unsolvable y → R x y

theorem sensible : Sensible H where
  refl := H.refl
  symm := H.symm
  trans := H.trans
  app := H.app
  abs := H.abs
  beta := H.beta
  equate h g := .uns ((uns_iff _).mp h) ((uns_iff _).mp g)

theorem least {R} (e : Sensible R) {a b} (h : H a b) : R a b := by
  induction h with
  | refl => exact e.refl _
  | symm _ h => exact e.symm h
  | trans _ _ h g => exact e.trans h g
  | app _ _ h g => exact e.app h g
  | abs _ h => exact e.abs h
  | beta => exact e.beta _ _
  | uns p q => exact e.equate ((uns_iff _).mpr p) ((uns_iff _).mpr q)

theorem correctTheory (a b) : H a b ↔ ∀ R, Sensible R → R a b :=
  ⟨fun h _ e => least e h,fun h => h H sensible⟩

def ConstantRange (f : Tm) :=
  ∀ x y, Closed x → Closed y → H (ap f x) (ap f y)

def InfiniteRange (f : Tm) :=
  ∃ x : Nat → Tm, (∀ i, Closed (x i)) ∧
    ∀ i j, i ≠ j → ¬ H (ap f (x i)) (ap f (x j))

def RangeProperty := ∀ f, Closed f → ConstantRange f ∨ InfiniteRange f

def Doubleton (f : Tm) :=
  Closed f ∧ ¬ H (ap f ident) (ap f bot) ∧
    ∀ x, Closed x → H (ap f x) (ap f ident) ∨ H (ap f x) (ap f bot)

def ExactRange (f : Tm) (n : Nat) :=
  Closed f ∧ ∃ y : Fin n → Tm,
    (∀ i, ∃ x, Closed x ∧ H (ap f x) (y i)) ∧
    (∀ i j, i ≠ j → ¬ H (y i) (y j)) ∧
    ∀ x, Closed x → ∃ i, H (ap f x) (y i)

theorem noEmptyRange (f) : ¬ ExactRange f 0 := by
  rintro ⟨_,_,_,_,all⟩
  obtain ⟨i,_⟩ := all ident ci
  exact Fin.elim0 i

theorem Trail.doubleton (p : Trail) (h : p.Complete) : Doubleton p.xi :=
  ⟨p.closedXi,p.distinct,fun _ c => p.exhaustive h c⟩

theorem Doubleton.refutes {f} (d : Doubleton f) : ¬ RangeProperty := by
  rintro h
  rcases h f d.1 with g|⟨x,c,r⟩
  · exact d.2.1 (g ident bot ci co)
  have a := d.2.2 _ (c 0)
  have b := d.2.2 _ (c 1)
  have z := d.2.2 _ (c 2)
  have same {i j : Nat} {v} (hi : H (ap f (x i)) v) (hj : H (ap f (x j)) v)
      (ne : i ≠ j) : False := r i j ne (hi.trans hj.symm)
  rcases a with a|a <;> rcases b with b|b
  · exact same a b (by decide)
  · rcases z with z|z
    · exact same a z (by decide)
    · exact same b z (by decide)
  · rcases z with z|z
    · exact same b z (by decide)
    · exact same a z (by decide)
  · exact same a b (by decide)

theorem padSol (n) : Sol (pad n) := by
  induction n with
  | zero => exact sol_ident
  | succ _ ih => exact .under ih

theorem padInj (n m) (h : H (pad n) (pad m)) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      have p : H (pad m) bot := (padApp m bot).symm.trans
        ((H.app h.symm (.refl _)).trans (H.beta (v 0) bot))
      exact (not_sol_bot (p.sol (padSol m))).elim
  | succ n ih =>
    cases m with
    | zero =>
      have p : H (pad n) bot := (padApp n bot).symm.trans
        ((H.app h (.refl _)).trans (H.beta (v 0) bot))
      exact (not_sol_bot (p.sol (padSol n))).elim
    | succ m =>
      exact congrArg Nat.succ (ih m ((padApp n bot).symm.trans
        ((H.app h (.refl _)).trans (padApp m bot))))

theorem identityInfinite : Closed ident ∧ InfiniteRange ident := by
  refine ⟨ci,pad,padClosed,?_⟩
  intro i j ne h
  exact ne (padInj i j ((H.beta (v 0) (pad i)).symm.trans (h.trans (H.beta (v 0) (pad j)))))

end RangeH
