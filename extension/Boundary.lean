import extension.Protection
import extension.FrontierSize

/- Tighten both sides of a first failure of protection. Work with raw
   structural approximations throughout, also at the holes. -/
namespace RangeH.Marks
open Tm Guard Frontier

variable {x y a b t u : Tm}

/-- A least common enlargement for the structural relation.
    No least upper bound in the range order is being asserted. -/
def Merge (x y a : Tm) := Approx x a ∧ Approx y a ∧
  ∀ ⦃t⦄, Approx x t → Approx y t → Approx a t

theorem mergeExists (p : Approx x a) (q : Approx y a) : ∃ b, Merge x y b := by
  induction a generalizing x y with
  | v i =>
    cases p with
    | erase h _ => exact ⟨y,.erase h (by simp),.refl _ _,fun _ _ r => r⟩
    | var => exact ⟨_,.var _,q,fun _ r _ => r⟩
  | lam a ih =>
    by_cases sx : Sol x
    case neg => exact ⟨y,.erase sx (by simp),.refl _ _,fun _ _ r => r⟩
    by_cases sy : Sol y
    case neg => exact ⟨x,.refl _ _,.erase sy (by simp),fun _ r _ => r⟩
    cases p with
    | erase h _ => exact (h sx).elim
    | abs p =>
      cases q with
      | erase h _ => exact (h sy).elim
      | abs q =>
        obtain ⟨b,l,r,k⟩ := ih p q
        refine ⟨lam b,.abs l,.abs r,?_⟩
        intro t ex ey
        cases ex with
        | erase h _ => exact (h sx).elim
        | abs ex =>
          cases ey with
          | erase h _ => exact (h sy).elim
          | abs ey => exact .abs (k ex ey)
  | ap f t ih ik =>
    by_cases sx : Sol x
    case neg => exact ⟨y,.erase sx (by simp),.refl _ _,fun _ _ r => r⟩
    by_cases sy : Sol y
    case neg => exact ⟨x,.refl _ _,.erase sy (by simp),fun _ r _ => r⟩
    cases p with
    | erase h _ => exact (h sx).elim
    | app p d =>
      cases q with
      | erase h _ => exact (h sy).elim
      | app q e =>
        obtain ⟨g,l,r,k⟩ := ih p q
        obtain ⟨w,i,j,m⟩ := ik d e
        refine ⟨ap g w,.app l i,.app r j,?_⟩
        intro t ex ey
        cases ex with
        | erase h _ => exact (h sx).elim
        | app ex fx =>
          cases ey with
          | erase h _ => exact (h sy).elim
          | app ey fy => exact .app (k ex ey) (m fx fy)

/-- Every strictly smaller pruning of the lower term that retains
    the reverse comparison is in the H-class of the upper term. -/
def Boundary (a t : Tm) :=
  ∀ ⦃u⦄, Approx u t → Below a u → H a u ∨ Twin u t

theorem minimalFailure (p : Below a t) (d : ¬ H a t) :
    ∃ u, Approx u t ∧ Below a u ∧ (¬ H a u) ∧ Boundary a u := by
  have aux (n) (t) (h : liveSize t ≤ n) (p : Below a t) (d : ¬ H a t) :
      ∃ u, Approx u t ∧ Below a u ∧ (¬ H a u) ∧ Boundary a u := by
    induction n using Nat.strongRecOn generalizing t with
    | ind n ih =>
      refine Classical.byContradiction fun bad => bad ⟨t,.refl _ _,p,d,?_⟩
      intro u e r
      rcases liveCompare e with lt|⟨_,k⟩
      · left
        apply Classical.byContradiction
        intro ne
        obtain ⟨v,q,j,g,w⟩ := ih _ (Nat.lt_of_lt_of_le lt h) u (Nat.le_refl _) r ne
        exact bad ⟨v,approxTrans q e,j,g,w⟩
      exact .inr k
  exact aux _ t (Nat.le_refl _) p d

theorem Boundary.congr (h : Boundary a t) (e : H a b) (k : Twin t u) : Boundary b u := by
  intro v d p
  exact (h (approxTrans d (forgetTwin k.flip)) ((Below.eq e).trans p)).imp
    (fun z => e.symm.trans z) (fun z => z.trans k)

theorem Boundary.abs (h : Boundary a t) : Boundary (lam a) (lam t) := by
  intro v d p
  cases d with
  | abs e => exact (h e (bodyBelow p)).imp H.abs Shape.abs
  | erase u _ => exact .inl (.uns (fun s => u (belowSol p s)) u)

theorem Slot.twin {f} (p : Slot f) (e : Twin a b) : Twin (f a) (f b) := by
  induction p with
  | hole => exact e
  | abs _ ih => exact .abs ih
  | left _ _ ih => exact .app ih (.refl _ _)
  | right _ _ ih => exact .app (.refl _ _) ih

end RangeH.Marks
