import extension.QuietShadow

/- Move to the exposed bodies when no high nested event requires
   its argument. The argument comparison uses the original terms. -/
namespace RangeH.Marks.Clock
open L Frontier
namespace Events

variable {m n d : Nat} {x y a b t : L} {c : Aim} {C : Tm → Tm} {u v : Tm}

private theorem bothBodies {R : Rank → Rank → Prop} {p : Rank} {f : L}
    (st : Stable R) (h : Link R x y) (s : Sol x.raw) (w : ∃ z, Turn (ap p x f).raw z) :
    ∃ fs gs r q k i j, Run x fs ∧ state x fs.length = lam r k i ∧
      Run y gs ∧ state y gs.length = lam q k j ∧
      Turns fs.length x.raw (.lam i.raw) ∧ Turns fs.length y.raw (.lam j.raw) ∧
      Link R i j := by
  obtain ⟨_,w⟩ := w
  obtain ⟨_,_,p,_⟩ := w.label _ rfl
  obtain ⟨fs,_,_,rx,ex,_⟩ := exposeLambda p rfl
  obtain ⟨gs,ry,l⟩ := h.run st s rx
  have z := (compare st h s rx (Nat.le_refl _)).1
  have hx := reached rx (Nat.le_refl _)
  have hy := reached ry (Nat.le_refl _)
  rw [ex] at hx z
  rw [ends l] at z
  generalize eq : state y gs.length = a' at hy z
  cases z with
  | erase bad => exact (bad (s.fwd hx.red)).elim
  | abs _ link => exact ⟨_,_,_,_,_,_,_,rx,ex,ry,eq,hx,by rw [ends l]; exact hy,link⟩

theorem veiledCut {σ τ : MapL} (s : Slot C) (l : Link Eq x y)
    (i : Inside u x.raw) (j : Inside v y.raw) (eq : u = v → x.raw = y.raw)
    (paths : VeiledArms n x y a b σ τ) (vs : Veil σ) (vt : Veil τ) (r : Link (Spread d) b a) (w : Shadow C x t)
    (z : ∀ z : L, Sync (C z.raw) (C x.raw) → Sol z.raw)
    (sb : Sol b.raw) (tb : ∃ z, Turn b.raw z) (tx : ∃ z, Turn x.raw z)
    (quiet : ¬ DeepCharge m x) (h : OpenChildren c m n d u v t) :
    Focus c C x.raw y.raw a.raw b.raw := by
  obtain ⟨_,k,o,e⟩ := w
  have live := z _ e
  have sx := k.raw.sol live
  obtain ⟨_,_,form⟩ := tx.choose_spec.source
  obtain ⟨_,_,formB⟩ := tb.choose_spec.source
  cases l with
  | erase bad => exact (bad sx).elim
  | var | abs => cases form
  | app _ left right =>
    cases r with
    | erase bad => exact (bad sb).elim
    | var | abs => cases formB
    | app _ lt rt =>
      obtain ⟨_,_,_,_,_,_,_,rx,ex,ry,ey,hx,hy,ls⟩ := bothBodies stableEq left sx.left tx
      obtain ⟨_,_,_,_,_,_,_,rb,eb,ra,ea,hb,ha,lb⟩ := bothBodies (spreadStable _) lt sb.left tb
      obtain ⟨rightPath,p,_,_,vs',vt',body⟩ := paths.align vs vt rx ex ry ey ra ea rb eb
      obtain ⟨a',b'⟩ := body.red
      rw [rawRise,rawRise] at a' b'
      have ux := hx.red.eqH.trans (((a'.trans vs'.red).lam.eqH).trans ha.red.eqH.symm)
      have uy := hy.red.eqH.trans (((b'.trans vt'.red).lam.eqH).trans hb.red.eqH.symm)
      have ax := (rightPath.base vs vt).1
      apply Focus.withArgument sb ux uy ax lt.raw rt.raw
      · intro y le
        cases k with
        | erase bad => exact (bad live).elim
        | app _ kl kr =>
          cases o with
          | erase bad => exact (bad live).elim
          | app _ ol _ =>
            have u' := (e.interval (s.approx (.app (.refl _ _) kr.raw))
              (s.approx (.app kl.raw (.refl _ _)))).symm.trans e
            have sync := demandLeft s kl.raw le u'
            have slot := s.compose (.left .hole y)
            obtain ⟨_,_,down,k',o',sy,live'⟩ := quietShadow slot kl ol sync live.left quiet rx
            rw [ex] at k' sy
            apply Focus.undo slot left.raw sx.left hx hy lt.raw sb.left ha hb
            apply Focus.abs (sb.left.fwd hb.red)
            cases k' with
            | erase bad => exact (bad live').elim
            | abs _ k' =>
              cases o' with
              | erase bad => exact (bad live').elim
              | abs _ o' =>
                rw [← fillRise,← fillRise] at body
                have ans := h _ _ _ _ _ _ _ _ (s.compose (.left (.abs .hole) y))
                  (.tail (down.extend (.single ⟨_,id,p,.under ..,by rw [liftId]⟩)) (.direct (.left ..)))
                  ⟨_,Link.raise stableEq k' (Eq.refl p),Link.raise stableEq o' (Eq.refl p),
                    by simpa only [id,rawRise,L.raw] using sy⟩
                  (by rw [rawRise]; exact (hx.inside i.left).under)
                  (by rw [rawRise]; exact (hy.inside j.left).under)
                  (by
                    intro a
                    rw [rawRise,rawRise]
                    rw [(Tm.ap.inj (eq a)).1] at hx
                    exact Tm.lam.inj (hx.sameEnd hy))
                  (Link.raise stableEq ls (Eq.refl p)) vs' vt' body
                  (Link.raise (spreadStable _) lb ((spreadStable d).same p))
                simpa only [rawRise,id] using ans
      intro op le
      cases k with
      | erase bad => exact (bad live).elim
      | app _ kl kr =>
        cases o with
        | erase bad => exact (bad live).elim
        | app _ _ o =>
          have u' := (e.interval (s.approx (.app kl.raw (.refl _ _)))
            (s.approx (.app (.refl _ _) kr.raw))).symm.trans e
          have sw := demandRight s kr.raw le u'
          exact rightPath.resolve vs vt (s.compose (.right op .hole)) right rt
            i.right j.right (fun a => (Tm.ap.inj (eq a)).2) kr o sw h

end Events

end RangeH.Marks.Clock
