import extension.OperatorInterval

/- Reuse the projection of a later application for the argument
   of an earlier one. Its root label may have risen in between. -/
namespace RangeH.Marks.Clock
open Frontier L

variable {n m d i j : Nat} {x y a b t : L} {rs : List Rank}

theorem Flow.raise (h : Flow n x y) (p) : Flow n (rise p x) (rise p y) := by
  induction h with
  | refl => exact .refl _
  | step k _ ih => exact .step (k.raise _) ih

namespace Events

def RightFlow (n : Nat) (x a : L) :=
  ∀ ⦃p f z⦄, x = ap p f z → ∃ q g u r, a = ap q g u ∧ Flow n (rise r z) u

theorem rightHere (h : Split n x a) : RightFlow n x a := by
  rintro p f z rfl
  obtain ⟨_,_,rfl,_,w⟩ := h.2 rfl
  exact ⟨_,_,_,zero,rfl,by rwa [riseZero]⟩

theorem rightLater (r : Run x rs) (u : i ≤ rs.length) (l : i ≤ j)
    (w : Forwards (j-i) (state x i).raw) (h : Split n (state x j) a) :
    RightFlow n (state x i) a := by
  intro p f z e
  obtain ⟨_,_,_,a'⟩ := forwardsLater r u l e w
  obtain ⟨_,_,rfl,_,k⟩ := h.2 a'
  exact ⟨_,_,_,_,rfl,k⟩

theorem raiseBoth {p q : Rank} (h : Flow n (rise p x) a) (k : Flow n (rise q y) b) :
    ∃ r, Flow n (rise r x) (rise r a) ∧ Flow n (rise r y) (rise r b) := by
  have e : join (join p q) p = join p q := by simp only [join]; congr 1 <;> omega
  have f : join (join p q) q = join p q := by simp only [join]; congr 1 <;> omega
  refine ⟨join p q,?_,?_⟩
  · simpa only [riseRise,e] using h.raise (join p q)
  simpa only [riseRise,f] using k.raise (join p q)

def Children (c : Aim) (m n d : Nat) (u v : Tm) (t : L) :=
  ∀ f g a b t' D, Slot D → Skip m t' t → Shadow D f t' →
    Inside u f.raw → Inside v g.raw → Link Eq f g → Flow n f a → Flow n g b →
    Link (Spread d) b a → Focus c D f.raw g.raw a.raw b.raw

variable {c : Aim} {u v : Tm} {C : Tm → Tm}

theorem shiftRight (s : Slot C) (l : Link Eq x y)
    (i : Inside u x.raw) (j : Inside v y.raw)
    (p : RightFlow n x a) (q : RightFlow n y b) (r : Link (Spread d) b a) (w : Shadow C x t)
    (z : ∀ z : L, Sync (C z.raw) (C x.raw) → Sol z.raw)
    (sb : Sol b.raw) (apx : ∃ u, Turn x.raw u)
    (fixed : FixedOperators c (operatorOf x.raw) (operatorOf y.raw) (operatorOf a.raw)
      (operatorOf b.raw)) (h : Children c m n d u v t) :
    Focus c C x.raw y.raw a.raw b.raw := by
  obtain ⟨_,k,o,e⟩ := w
  have live := z _ e
  have sx := k.raw.sol live
  obtain ⟨_,apx⟩ := apx
  obtain ⟨_,_,a'⟩ := apx.source
  cases l with
  | erase w => exact (w sx).elim
  | var | abs => cases a'
  | app _ left right =>
    obtain ⟨_,_,_,_,rfl,f⟩ := p rfl
    obtain ⟨_,_,_,_,rfl,g⟩ := q rfl
    cases r with
    | erase w => exact (w sb).elim
    | app _ left' right' =>
      cases k with
      | erase w => exact (w live).elim
      | app _ kl kr =>
        cases o with
        | erase w => exact (w live).elim
        | app _ _ o =>
          apply Focus.rightOnly s sb left.raw left'.raw fixed
          intro op le
          have e' := (e.interval (s.approx (.app kl.raw (.refl _ _)))
            (s.approx (.app (.refl _ _) kr.raw))).symm.trans e
          have sw := demandRight s kr.raw le e'
          obtain ⟨w,f,g⟩ := raiseBoth f g
          have h' := h _ _ _ _ _ _ (s.compose (.right op .hole))
            ⟨_,id,w,.right ..,by rw [liftId]⟩
            ⟨_,Link.raise stableEq kr (Eq.refl w),Link.raise stableEq o (Eq.refl w),
              by simpa only [rawRise,id] using sw⟩
            (by rw [rawRise]; exact i.right) (by rw [rawRise]; exact j.right)
            (Link.raise stableEq right (Eq.refl w)) f g (Link.raise (spreadStable _) right'
              ((spreadStable d).same w))
          simpa only [rawRise,id] using h'

end Events

end RangeH.Marks.Clock
