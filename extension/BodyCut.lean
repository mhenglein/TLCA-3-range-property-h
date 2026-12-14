import extension.BodyArms

/- Agreement on the two bodies and on the original arguments
   suffices, even for a nontrivial interval in the preorder. -/
namespace RangeH.Marks.Clock
open L Frontier

def DirectCall (x : Tm) := ∃ b a, x = .ap (.lam b) a

namespace Events

variable {m n d : Nat} {x y a b t : L} {c : Aim} {C : Tm → Tm} {u v : Tm}

theorem bodyCut (s : Slot C) (l : Link Eq x y)
    (i : Inside u x.raw) (j : Inside v y.raw) (eq : u = v → x.raw = y.raw)
    (paths : Arms n x y a b) (r : Link (Spread d) b a) (w : Shadow C x t)
    (z : ∀ z : L, Sync (C z.raw) (C x.raw) → Sol z.raw)
    (sb : Sol b.raw) (direct : DirectCall x.raw) (h : RouteChildren c m n d u v t) :
    Focus c C x.raw y.raw a.raw b.raw := by
  obtain ⟨_,k,o,e⟩ := w
  have live := z _ e
  have sx := k.raw.sol live
  obtain ⟨_,_,form⟩ := direct
  cases l with
  | erase bad => exact (bad sx).elim
  | var | abs => cases form
  | app _ left right =>
    cases left with
    | erase bad => exact (bad sx.left).elim
    | var | app => cases form
    | abs hl left =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,p,q,rfl,rfl,aa,bb,body⟩ := paths.align r sb
      obtain ⟨a',b'⟩ := body.red
      have ax := aa.raw
      rw [rawAdjust,rawAdjust] at a' b'
      rw [rawRise] at ax
      cases r with
      | erase bad => exact (bad sb).elim
      | app _ lt rt =>
        apply Focus.app sb a'.lam b'.lam ax lt.raw rt.raw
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
              cases kl with
              | erase bad => exact (bad live.left).elim
              | abs _ kl =>
                cases ol with
                | erase bad => exact (bad live.left).elim
                | abs _ ol =>
                  cases lt with
                  | erase bad => exact (bad sb.left).elim
                  | abs _ lt =>
                    apply Focus.abs sb.left
                    have ans := h _ _ _ _ _ _ (s.compose (.left (.abs .hole) y))
                      (.tail (.single Flex.body) (Skip.flex (.direct (.left ..))))
                      ⟨_,adjustLink stableEq kl p q,adjustLink stableEq ol p q,
                        by simpa only [id,rawAdjust,L.raw] using sync⟩
                      (by rw [rawAdjust]; exact i.left.under)
                      (by rw [rawAdjust]; exact j.left.under)
                      (by intro a; rw [rawAdjust,rawAdjust]; exact Tm.lam.inj (Tm.ap.inj (eq a)).1)
                      (adjustLink stableEq left p q) body (adjustLink (spreadStable _) lt p q)
                    simpa only [rawAdjust,id] using ans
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
            obtain ⟨w,f,g⟩ := raiseBoth aa bb
            have ans := h _ _ _ _ _ _ (s.compose (.right op .hole))
              (.single (Skip.flex ⟨_,id,w,.right ..,by rw [liftId]⟩))
              ⟨_,Link.raise stableEq kr (Eq.refl w),Link.raise stableEq o (Eq.refl w),
                by simpa only [rawRise,id] using sw⟩
              (by rw [rawRise]; exact i.right) (by rw [rawRise]; exact j.right)
              (by intro a; rw [rawRise,rawRise]; exact (Tm.ap.inj (eq a)).2)
              (Link.raise stableEq right (Eq.refl w)) (routes f g)
              (Link.raise (spreadStable _) rt ((spreadStable d).same w))
            simpa only [rawRise,id] using ans

end Events

end RangeH.Marks.Clock
