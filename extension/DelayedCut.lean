import extension.VariableDescent

/- Undo the additional target events in the argument slot. If
   one argument is unsolvable, all four are unsolvable. -/
namespace RangeH.Marks.Clock
open Frontier L
namespace Events

variable {n m d : Nat} {x y a b t : L}

def DelayedPair (n : Nat) (x y a b : L) :=
  ∀ ⦃p f u q g v⦄, x = ap p f u → y = ap q g v →
    ∃ r i z s j w, a = ap r i z ∧ b = ap s j w ∧ ReturnsTo n u v z w

theorem leftDelay (f : Delayed n x a) (g : Split n y b) : DelayedPair n x y a b := by
  rintro _ _ _ _ _ _ e rfl
  obtain ⟨_,_,_,rfl,k⟩ := f e
  obtain ⟨_,_,rfl,_,l⟩ := g.2 rfl
  exact ⟨_,_,_,_,_,_,rfl,rfl,.inl ⟨k,l⟩⟩

theorem rightDelay (f : Split n x a) (g : Delayed n y b) : DelayedPair n x y a b := by
  rintro _ _ _ _ _ _ rfl e
  obtain ⟨_,_,rfl,_,k⟩ := f.2 rfl
  obtain ⟨_,_,_,rfl,l⟩ := g e
  exact ⟨_,_,_,_,_,_,rfl,rfl,.inr ⟨k,l⟩⟩

theorem ReturnsTo.undo {c : Aim} {C : Tm → Tm}
    (h : ReturnsTo n x y a b) (s : Slot C) (l : Approx x.raw y.raw) (r : Link (Spread d) b a)
    (f : ∀ u v w, Routes n (rise w x) (rise w y) (rise w u) (rise w v) →
      Link (Spread d) (rise w v) (rise w u) →
      Focus c C (rise w x).raw (rise w y).raw (rise w u).raw (rise w v).raw) :
    Focus c C x.raw y.raw a.raw b.raw := by
  obtain ⟨sx,sy⟩ := h.live
  by_cases t : Sol x.raw
  · have z := sy.mp (l.sol t)
    obtain ⟨_,_,_,w,i,j,k,e⟩ := h.matchUp r z
    apply Focus.undo s l t (.nil _) (.nil _) r.raw z i j
    simpa only [rawRise] using f _ _ w e (Link.raise (spreadStable _) k ((spreadStable d).same w))
  have i : ¬ Sol a.raw := fun u => t (sx.mpr u)
  have j : ¬ Sol b.raw := fun u => i (r.raw.sol u)
  have v : Sync x.raw y.raw := ⟨0,.erase t (fun _ k => j (sy.mp k))⟩
  apply Focus.lift s l r.raw
  cases c with
  | equal => exact v.eqH
  | source => exact v
  | target => exact ⟨0,.erase j (fun _ => i)⟩
  | interval => exact fun _ _ q => (H.toBot j).trans (H.toBot (fun e => i (q.sol e))).symm

def RouteChildren (c : Aim) (m n d : Nat) (u v : Tm) (t : L) :=
  ∀ f g a b t' D, Slot D → Relation.TransGen (Flex m) t' t → Shadow D f t' →
    Inside u f.raw → Inside v g.raw → (u = v → f.raw = g.raw) →
    Link Eq f g → Routes n f g a b →
    Link (Spread d) b a → Focus c D f.raw g.raw a.raw b.raw

variable {c : Aim} {u v : Tm} {C : Tm → Tm}

theorem delayedRight (s : Slot C) (l : Link Eq x y)
    (i : Inside u x.raw) (j : Inside v y.raw) (eq : u = v → x.raw = y.raw)
    (p : DelayedPair n x y a b) (r : Link (Spread d) b a) (w : Shadow C x t)
    (z : ∀ z : L, Sync (C z.raw) (C x.raw) → Sol z.raw)
    (sb : Sol b.raw) (apx : ∃ u, Turn x.raw u)
    (fixed : FixedOperators c (operatorOf x.raw) (operatorOf y.raw) (operatorOf a.raw)
      (operatorOf b.raw)) (h : RouteChildren c m n d u v t) :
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
    obtain ⟨_,_,_,_,_,_,rfl,rfl,paths⟩ := p rfl rfl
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
          apply paths.undo (s.compose (.right op .hole)) right.raw right'
          intro _ _ w paths' links
          have h' := h _ _ _ _ _ _ (s.compose (.right op .hole))
            (.single (Skip.flex ⟨_,id,w,.right ..,by rw [liftId]⟩))
            ⟨_,Link.raise stableEq kr (Eq.refl w),Link.raise stableEq o (Eq.refl w),
              by simpa only [rawRise,id] using sw⟩
            (by rw [rawRise]; exact i.right) (by rw [rawRise]; exact j.right)
            (by intro e; rw [rawRise,rawRise]; exact (Tm.ap.inj (eq e)).2)
            (Link.raise stableEq right (Eq.refl w)) paths' links
          simpa only [rawRise,id] using h'

end Events

end RangeH.Marks.Clock
