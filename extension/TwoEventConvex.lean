import extension.TwoEventScreen

/- A pair of prices on each history. Adjacent prices overlap
   and the first differences are nonbeforeFall. -/
namespace RangeH.Marks.Clock.TwoEvent.History
open Frontier

def SameTicks (f g : Nat → Nat) := f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 ∧ f 3 = g 3

def Blend (f g : Nat → Nat) (p q : Word) :=
  cost g p = cost f q ∧ 2 * cost g p ≤ cost f p + cost g q

variable {f g : Nat → Nat} {p q r : Word} {x y a b u : L} {P Q : List Word}

theorem blendClosed (e : SameTicks f g) : ClosedUnder (Blend f g) := by
  refine ⟨by simp [Blend,cost],?_,?_⟩
  · intro a b x y h k
    simp [Blend,cost] at *
    constructor <;> omega
  intro p q h c
  obtain ⟨_,_,_,_⟩ := e
  cases c <;> simp [Blend,cost,tick] at * <;> constructor <;> omega

private theorem afterRise (l : Path (Blend f g) p q) (s : cost f p ≤ cost g p) :
    cost f p ≤ cost f q ∧ cost f q ≤ cost g q := by
  induction l with
  | refl => exact ⟨Nat.le_refl _,s⟩
  | head e _ i =>
    unfold Blend at e
    obtain ⟨_,_⟩ := i (by omega)
    omega

private theorem beforeFall (l : Path (Blend f g) p q) (s : cost g q ≤ cost f q) :
    cost f q ≤ cost f p ∧ cost g p ≤ cost f p := by
  induction l with
  | refl => exact ⟨Nat.le_refl _,s⟩
  | head e _ i =>
    unfold Blend at e
    obtain ⟨_,_⟩ := i s
    omega

theorem noPeak (l : Path (Blend f g) p r) (h : Path (Blend f g) r q) :
    cost f r ≤ max (cost f p) (cost f q) := by
  rcases Nat.le_total (cost f r) (cost g r) with a|b
  · exact Nat.le_trans (afterRise h a).1 (Nat.le_max_right ..)
  exact Nat.le_trans (beforeFall l b).1 (Nat.le_max_left ..)

theorem blendCap (s : 1 ≤ f 2) (g : Nat → Nat) (P Q) :
    ∃ m, ∀ r, Between (Blend f g) P Q r → Operand.fuel r < m := by
  refine ⟨(P.map (cost f)).sum + (Q.map (cost f)).sum + 1,?_⟩
  rintro r ⟨⟨p,v,l⟩,⟨q,w,h⟩⟩
  have low (r) : Operand.fuel r ≤ cost f r := by
    induction r with
    | nil => simp [cost,Operand.fuel]
    | cons i r ih =>
      by_cases e : i = 2
      · subst i; simp [cost,Operand.fuel] at *; omega
      simp [cost,Operand.fuel,e] at *; omega
  have high {p : Word} {P : List Word} (v : p ∈ P) : cost f p ≤ (P.map (cost f)).sum := by
    induction P with
    | nil => cases v
    | cons q P i =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp v with rfl|e
      · omega
      have := i e
      omega
  have := high v
  have := high w
  have := low r
  have := noPeak l h
  omega

/-- It suffices to check the live positions read by any pruning
    agreeing with the lower result after common development. -/
theorem convex (e : SameTicks f g) (s : 1 ≤ f 2)
    (l : Match Eq x y) (p : Trip P x a) (q : Trip Q y b)
    (t : Match Eq u b) (k : Sync u.raw b.raw) (w : Match (Blend f g) u a) :
    Sync x.raw y.raw ∧ Sync b.raw a.raw :=
  screen (blendClosed e) l p q t k w (blendCap s _)

end RangeH.Marks.Clock.TwoEvent.History
