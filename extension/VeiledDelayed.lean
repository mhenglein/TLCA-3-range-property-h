import extension.VeiledChildren

/- With the operator comparison settled, undo the delayed projection
   in the argument slot of the original, unexpanded applications. -/
namespace RangeH.Marks.Clock.Events
open Frontier L

variable {n m d : Nat} {x y a b t : L} {σ τ : MapL}
  {c : Aim} {u v : Tm} {C : Tm → Tm}

theorem Veil.operatorRed (vs : Veil σ) (tb : ∃ z, Turn b.raw z) :
    Red (operatorOf (fill σ b).raw) (operatorOf b.raw) := by
  obtain ⟨_,k⟩ := tb
  obtain ⟨_,_,e⟩ := k.source
  cases b with
  | v | lam => cases e
  | ap _ f _ => exact vs.red (x := f)

theorem veiledDelayed (s : Slot C) (l : Link Eq x y)
    (i : Inside u x.raw) (j : Inside v y.raw) (eq : u = v → x.raw = y.raw)
    (p : DelayedPair n x y (fill σ a) (fill τ b)) (vs : Veil σ) (vt : Veil τ)
    (r : Link (Spread d) b a) (w : Shadow C x t)
    (z : ∀ z : L, Sync (C z.raw) (C x.raw) → Sol z.raw)
    (sb : Sol b.raw) (tb : ∃ z, Turn b.raw z) (apx : ∃ u, Turn x.raw u)
    (fixed : FixedOperators c (operatorOf x.raw) (operatorOf y.raw) (operatorOf a.raw)
      (operatorOf b.raw)) (h : OpenChildren c m n d u v t) :
    Focus c C x.raw y.raw a.raw b.raw := by
  obtain ⟨_,k,o,e⟩ := w
  have live := z _ e
  have sx := k.raw.sol live
  obtain ⟨_,apx⟩ := apx
  obtain ⟨_,_,a'⟩ := apx.source
  obtain ⟨_,tb⟩ := tb
  obtain ⟨_,_,b'⟩ := tb.source
  cases l with
  | erase w => exact (w sx).elim
  | var | abs => cases a'
  | app _ left right =>
    cases r with
    | erase w => exact (w sb).elim
    | var | abs => cases b'
    | app _ left' right' =>
      obtain ⟨_,_,_,_,_,_,ea,eb,paths⟩ := p rfl rfl
      rw [fill] at ea eb
      cases ea
      cases eb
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
          exact paths.resolve vs vt (s.compose (.right op .hole)) right right'
            i.right j.right (fun a => (Tm.ap.inj (eq a)).2) kr o sw h

end RangeH.Marks.Clock.Events
