import extension.VeiledCut

/- When the projections agree, child comparisons still take
   place before the two substitutions. -/
namespace RangeH.Marks.Clock
open L Frontier
namespace Events

variable {σ τ : MapL} {C : Tm → Tm} {c : Aim} {x y a b t : L} {m n d : Nat} {p : Rank}

theorem Veil.body {k : Mode} (_h : Veil σ) (r : Rooted a.raw)
    (w : Flow n (lam p k x) (fill σ a)) :
    ∃ z, a = lam p k z ∧ Flow n x (fill (shiftL σ) z) := by
  obtain ⟨_,e,g⟩ := w.abs
  cases a with
  | v => exact (r _ (.refl _)).elim
  | ap => cases e
  | lam => cases e; exact ⟨_,rfl,g⟩

theorem Veil.children (_h : Veil σ) (r : Rooted a.raw) (w : Split n (ap p x y) (fill σ a)) :
    ∃ f g, a = ap p f g ∧ Flow n x (fill σ f) ∧ Flow n y (fill σ g) := by
  obtain ⟨_,_,e,i,j⟩ := w.2 rfl
  cases a with
  | v => exact (r _ (.refl _)).elim
  | lam => cases e
  | ap => cases e; exact ⟨_,_,rfl,i,j⟩

theorem veiledCommon {u v : Tm} (s : Slot C) (l : Link Eq x y)
    (i : Inside u x.raw) (j : Inside v y.raw) (eq : u = v → x.raw = y.raw)
    (p : Split n x (fill σ a)) (q : Split n y (fill τ b))
    (vs : Veil σ) (vt : Veil τ) (r : Link (Spread d) b a) (w : Shadow C x t)
    (h : OpenChildren c m n d u v t) :
    Focus c C x.raw y.raw a.raw b.raw := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨z,k,o,e⟩ := w
  have px := p.1.raw.trans vs.red
  have qy := q.1.raw.trans vt.red
  have sz := Focus.live s px qy r.raw bad e
  obtain ⟨sx,sb,ra,rb⟩ := anchored (c := c) l.raw px.eqH qy.eqH r.raw
    (fun g => bad (Focus.lift s l.raw r.raw g))
  apply bad
  cases l with
  | erase w => exact (w sx).elim
  | var =>
    have g := vs.red (x := a)
    rw [p.1.atVar] at g
    exact (ra _ (redNormalAbove (.refl _) (.var _) (.eq g.eqH))).elim
  | abs _ d =>
    obtain ⟨_,rfl,f⟩ := vs.body ra p.1
    obtain ⟨_,rfl,g⟩ := vt.body rb q.1
    cases r with
    | erase l => exact (l sb).elim
    | abs _ r =>
      cases k with
      | erase z => exact (z sz).elim
      | abs _ k =>
        cases o with
        | erase z => exact (z sz).elim
        | abs _ o =>
          exact Focus.abs sb (h _ _ _ _ _ _ _ _ (s.compose (.abs .hole)) (.single (.direct (.under ..)))
            ⟨_,k,o,e⟩ i.under j.under (fun e => Tm.lam.inj (eq e)) d vs.shift vt.shift (routes f g) r)
  | app _ d f =>
    obtain ⟨_,_,rfl,f₁,f₂⟩ := vs.children ra p
    obtain ⟨_,_,rfl,g₁,g₂⟩ := vt.children rb q
    cases r with
    | erase z => exact (z sb).elim
    | app _ l' r' =>
      cases k with
      | erase z => exact (z sz).elim
      | app _ k a =>
        cases o with
        | erase z => exact (z sz).elim
        | app _ o b =>
          apply Focus.app sb (f₁.raw.trans vs.red) (g₁.raw.trans vt.red) (f₂.raw.trans vs.red) l'.raw r'.raw
          · intro t d'
            have e' := (e.interval (s.approx (.app (.refl _ _) a.raw))
              (s.approx (.app k.raw (.refl _ _)))).symm.trans e
            exact h _ _ _ _ _ _ _ _ (s.compose (.left .hole t)) (.single (.direct (.left ..)))
              ⟨_,k,o,demandLeft s k.raw d' e'⟩ i.left j.left
              (fun e => (Tm.ap.inj (eq e)).1) d vs vt (routes f₁ g₁) l'
          intro t d'
          have e' := (e.interval (s.approx (.app k.raw (.refl _ _)))
            (s.approx (.app (.refl _ _) a.raw))).symm.trans e
          exact h _ _ _ _ _ _ _ _ (s.compose (.right t .hole)) (.single (.direct (.right ..)))
            ⟨_,a,b,demandRight s a.raw d' e'⟩ i.right j.right
            (fun e => (Tm.ap.inj (eq e)).2) f vs vt (routes f₂ g₂) r'

end Events

end RangeH.Marks.Clock
