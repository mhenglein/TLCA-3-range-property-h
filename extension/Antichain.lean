import extension.HeadClocks

/- Repeated comparison produces arbitrarily large finite antichains of
   β-reducts of either partner. The structural order links these reducts
   through intervening terms from the other H-class. -/
namespace RangeH.Marks
open Frontier

variable {a b x y z : Tm}

/-- Put a reduct of b between two structural approximations. -/
private def Across (b x z : Tm) : Prop :=
  ∃ y, Red b y ∧ Approx x y ∧ Approx y z

private theorem Across.approx (p : Across b x z) : Approx x z := by
  obtain ⟨_,_,l,r⟩ := p
  exact approxTrans l r

private theorem Across.trans (p : Across b x y) (q : Across b y z) : Across b x z := by
  obtain ⟨_,t,l,r⟩ := p
  exact ⟨_,t,l,approxTrans r q.approx⟩

/-- The final endpoint can be reduced further. Copy that reduction
    backwards to the intervening term and then to the first endpoint. -/
private theorem Across.follow (p : Across b x z) {v} (h : Red z v) :
    ∃ u, Red x u ∧ Across b u v := by
  obtain ⟨_,t,l,r⟩ := p
  obtain ⟨_,s,j⟩ := followRight r h
  obtain ⟨_,w,i⟩ := followRight l s
  exact ⟨_,w,_,t.trans s,i,j⟩

/-- The terms are indexed from the top down. Any further reduct of the
    top endpoint still admits n entries below it, possibly revised. -/
private theorem alternating (l : Below a b) (r : Below b a) (n : Nat) :
    ∃ t, Red a t ∧ ∀ v, Red t v → ∃ f : Fin n → Tm,
      (∀ i, Red a (f i)) ∧ (∀ i j, i < j → Across b (f j) (f i)) ∧
      (∀ i, Across b (f i) v) := by
  induction n with
  | zero =>
    exact ⟨a,.refl _,fun _ _ => ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨t,p,k⟩ := ih
    obtain ⟨x,y,z,i,j,s,e,d⟩ :=
      sandwich (Below.trans (.eq p.eqH.symm) l) (r.trans (.eq p.eqH))
    have step : Across b x z := ⟨y,j,e,d⟩
    refine ⟨z,p.trans s,?_⟩
    intro v h
    obtain ⟨u,w,g⟩ := step.follow h
    obtain ⟨f,red,ord,top⟩ := k u (i.trans w)
    refine ⟨Fin.cases u f,?_,?_,?_⟩
    · intro a
      cases a using Fin.cases with
      | zero => exact p.trans (i.trans w)
      | succ a => exact red a
    · intro a c lt
      cases c using Fin.cases with
      | zero => exact (Nat.not_lt_zero a.val lt).elim
      | succ c =>
        cases a using Fin.cases with
        | zero => exact top c
        | succ a => exact ord a c (Nat.lt_of_succ_lt_succ lt)
    · intro a
      cases a using Fin.cases with
      | zero => exact g
      | succ a => exact (top a).trans g

/-- Any two linked reducts of a lie on different β-branches. -/
private theorem Across.separate (p : Across b x z) (ne : ¬ H a b)
    (rx : Red a x) (r : Red x z ∨ Red z x) : False := by
  obtain ⟨_,s,l,q⟩ := p
  exact ne (rx.eqH.trans ((intervalOfRed l q r).trans s.eqH.symm))

/-- A strict failure of antisymmetry forces arbitrarily large finite
    antichains for β-reduction inside every cone of reducts of a.
    They can simultaneously be chosen as a chain for Approx. -/
theorem betaAntichains (l : Below a b) (r : Below b a) (ne : ¬ H a b)
    {u} (p : Red a u) (n : Nat) :
    ∃ f : Fin n → Tm, (∀ i, Red u (f i)) ∧
      (∀ i j, i < j → Approx (f j) (f i)) ∧ (∀ i j, Red (f i) (f j) → i = j) := by
  obtain ⟨t,_,k⟩ :=
    alternating (Below.trans (.eq p.eqH.symm) l) (r.trans (.eq p.eqH)) n
  obtain ⟨f,red,ord,_⟩ := k t (.refl t)
  refine ⟨f,red,fun i j h => (ord i j h).approx,?_⟩
  intro i j h
  by_cases less : i < j
  · exact ((ord i j less).separate ne (p.trans (red j)) (.inr h)).elim
  by_cases more : j < i
  · exact ((ord j i more).separate ne (p.trans (red i)) (.inl h)).elim
  omega

/-- Excluding antichains of one fixed finite size in even one cone
    suffices. The reducts may have unbounded size. -/
theorem boundedWidthCriterion (l : Below a b) (r : Below b a) {u} (p : Red a u)
    (n : Nat) (bound : ∀ f : Fin n → Tm, (∀ i, Red u (f i)) →
      ∃ i j, i ≠ j ∧ Red (f i) (f j)) : H a b := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨f,red,_,sep⟩ := betaAntichains l r ne p n
  obtain ⟨i,j,d,h⟩ := bound f red
  exact d (sep i j h)

end RangeH.Marks
