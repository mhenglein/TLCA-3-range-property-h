import extension.LastDemand

/- At a cut the arguments in the two rows compare in both
   directions. This lets us change the sibling in the context,
   even when it comes from the middle of the interval. -/
namespace RangeH.Marks.Clock
open L Frontier
namespace Events

variable {C : Tm → Tm} {c : Aim} {x y a b t : L} {m n : Nat}

theorem shadowChildrenSame {R} {u v : Tm} (s : Slot C) (l : Link Eq x y)
    (i : Inside u x.raw) (j : Inside v y.raw)
    (p : Split n x a) (q : Split n y b) (r : Link R b a) (w : Shadow C x t)
    (h : ∀ f g a b t' D, Slot D → Move m t' t → Shadow D f t' →
      Inside u f.raw → Inside v g.raw → (x.raw = y.raw → f.raw = g.raw) →
      Link Eq f g → Flow n f a → Flow n g b →
      Link R b a → Focus c D f.raw g.raw a.raw b.raw) :
    Focus c C x.raw y.raw a.raw b.raw := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,k,o,e⟩ := w
  have sz := Focus.live s p.1.raw q.1.raw r.raw bad e
  have sx := k.raw.sol sz
  have sb := (l.raw.sol sx).fwd q.1.raw
  apply bad
  cases l with
  | erase w => exact (w sx).elim
  | var =>
    rw [p.1.atVar,q.1.atVar]
    cases c with
    | equal => exact H.refl _
    | source | target => exact Sync.refl _
    | interval =>
      intro t y _
      cases y with
      | var => exact .refl _
      | erase z => exact (z (.var _ _)).elim
  | abs _ d =>
    obtain ⟨_,rfl,f⟩ := p.1.abs
    obtain ⟨_,rfl,g⟩ := q.1.abs
    cases r with
    | erase l => exact (l sb).elim
    | abs _ r =>
      cases k with
      | erase z => exact (z sz).elim
      | abs _ k =>
        cases o with
        | erase z => exact (z sz).elim
        | abs _ o =>
          exact Focus.abs sb (h _ _ _ _ _ _ (s.compose (.abs .hole)) (.under ..)
            ⟨_,k,o,e⟩ i.under j.under (fun e => Tm.lam.inj e) d f g r)
  | app _ d f =>
    obtain ⟨_,_,rfl,f₁,f₂⟩ := p.2 rfl
    obtain ⟨_,_,rfl,g₁,g₂⟩ := q.2 rfl
    cases r with
    | erase z => exact (z sb).elim
    | app _ l' r' =>
      cases k with
      | erase z => exact (z sz).elim
      | app _ k a =>
        cases o with
        | erase z => exact (z sz).elim
        | app _ o b =>
          apply Focus.app sb f₁.raw g₁.raw f₂.raw l'.raw r'.raw
          · intro t d'
            have e' := (e.interval (s.approx (.app (.refl _ _) a.raw))
              (s.approx (.app k.raw (.refl _ _)))).symm.trans e
            exact h _ _ _ _ _ _ (s.compose (.left .hole t)) (.left ..)
              ⟨_,k,o,demandLeft s k.raw d' e'⟩ i.left j.left
              (fun e => (Tm.ap.inj e).1) d f₁ g₁ l'
          intro t d'
          have e' := (e.interval (s.approx (.app k.raw (.refl _ _)))
            (s.approx (.app (.refl _ _) a.raw))).symm.trans e
          exact h _ _ _ _ _ _ (s.compose (.right t .hole)) (.right ..)
            ⟨_,a,b,demandRight s a.raw d' e'⟩ i.right j.right
            (fun e => (Tm.ap.inj e).2) f f₂ g₂ r'

theorem shadowChildren {R} {u v : Tm} (s : Slot C) (l : Link Eq x y)
    (i : Inside u x.raw) (j : Inside v y.raw)
    (p : Split n x a) (q : Split n y b) (r : Link R b a) (w : Shadow C x t)
    (h : ∀ f g a b t' D, Slot D → Move m t' t → Shadow D f t' →
      Inside u f.raw → Inside v g.raw → Link Eq f g → Flow n f a → Flow n g b →
      Link R b a → Focus c D f.raw g.raw a.raw b.raw) :
    Focus c C x.raw y.raw a.raw b.raw := by
  apply shadowChildrenSame (m := m) s l i j p q r w
  exact fun _ _ _ _ _ _ sl mv z f g _ => h _ _ _ _ _ _ sl mv z f g

end Events

end RangeH.Marks.Clock
