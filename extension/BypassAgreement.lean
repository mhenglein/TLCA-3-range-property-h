import extension.IdentitySteps

/- Agreement at a common target by induction on its size and then
   on a complete run. At a crossing on one side only, first copy
   the reduction to I and then move to the argument of the target. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard
namespace Rule

variable {g h : Rule} {x y z t u : Tm}

theorem Span.bypass (d : Span g h x y z) (j : g.Bypass) (k : h.Bypass) : Sync x y := by
  obtain ⟨l,p,q⟩ := d
  generalize sz : weight z = n
  induction n using Nat.strongRecOn generalizing x y z with
  | ind n outer =>
    apply Classical.byContradiction
    intro bad
    have s : Sol x := Fails.live (g := g) (h := h) ⟨⟨l,p,q⟩,bad⟩
    obtain ⟨m,t,run⟩ := completeExists s
    induction m using Nat.strongRecOn generalizing x y t with
    | ind m inner =>
      cases l with
      | erase e => exact e s
      | var => exact bad (.refl _)
      | abs l =>
        obtain ⟨_,rfl,a⟩ := p.under
        rw [weight] at sz
        exact bad ((outer _ (by omega) l a q.atLam rfl).abs l)
      | @app f r a b l w =>
        have lw := Shape.app l w
        have live := lw.sol s
        rcases p.casesApp with split|cross
        · obtain ⟨_,_,u,v,e,rfl,i,d⟩ := split
          cases e
          rw [weight] at sz
          rcases q.casesApp with split'|cross'
          · obtain ⟨_,_,_,_,e,t,p',q'⟩ := split'
            cases e
            cases t
            exact bad (Sync.app (outer _ (by omega) l i p' rfl) l
              (outer _ (by omega) w d q' rfl) w)
          have c : Below v b := (Below.eq d.red.eqH.symm).trans
            (Directed.below ⟨_,_,.refl _,.refl _,w⟩)
          obtain ⟨eq,v'⟩ := bypassRight l s.left live cross' i c k
          exact bad (eq.app l (outer _ (by omega) w d v' rfl) w)
        rcases q.casesApp with split'|cross'
        · obtain ⟨_,_,u,v,e,rfl,i,d⟩ := split'
          cases e
          rw [weight] at sz
          have c : Below a v := (Directed.below ⟨_,_,.refl _,.refl _,w⟩).trans
            (.eq d.red.eqH)
          obtain ⟨eq,v'⟩ := bypassLeft l s cross i c j
          exact bad (eq.app l (outer _ (by omega) w v' d rfl) w)
        have pos := cross.moves s run
        obtain ⟨moves,stop⟩ := run
        cases moves with
        | nil => cases pos
        | next a b =>
          obtain ⟨_,a',l',back⟩ := a.matching lw s
          exact inner _ (Nat.lt_succ_self _) l' (cross.cut a) (cross'.cut a')
            (fun e => bad (back e)) (s.fwd a.red) _ ⟨b,stop⟩

theorem bypassBelow (l : Approx x y) (p : g.Path x t) (q : h.Path y u) (r : Approx u t)
    (i : g.Bypass) (j : h.Bypass) (d : h.Down) : Sync x y ∧ Sync u t := by
  apply Classical.byContradiction
  intro e
  obtain ⟨_,_,s,z⟩ := close l p q r d e
  exact z (s.bypass i j)

theorem bypassAbove (l : Approx x y) (p : g.Path x t) (q : h.Path y u) (r : Approx u t)
    (i : g.Bypass) (j : h.Bypass) (d : g.Up) : Sync x y ∧ Sync u t := by
  obtain ⟨_,a,b,k⟩ := p.copyUp d l
  obtain ⟨_,w,z⟩ := q.cross a
  have s := Span.bypass ⟨approxTrans r b,w,z⟩ i j
  have e := s.interval r b
  exact ⟨k (e.symm.trans s),e⟩

theorem bypassAgree (l : Approx x y) (p : g.Path x t) (q : h.Path y u) (r : Approx u t)
    (i : g.Bypass) (j : h.Bypass) : Sync x y ∧ Sync u t := by
  by_cases a : g.Up
  · exact bypassAbove l p q r i j a
  by_cases b : h.Down
  · exact bypassBelow l p q r i j b
  apply noCrossing l p q r
  · rintro _ _ _ _ s e ⟨_,_,_,_,rfl,rfl,w⟩
    exact a (i s e (.inl (Parts.apps.mpr w))).2.2.1
  rintro _ _ _ _ s e ⟨_,_,_,_,rfl,rfl,w⟩
  exact b (j s e (.inr (Parts.apps.mpr w))).2.2.2.1

theorem directAgree (l : Approx x y) (p : direct.Path x t) (q : direct.Path y u)
    (r : Approx u t) : Sync x y ∧ Sync u t :=
  bypassAgree l p q r directBypass directBypass

/-- Choose the class independently for each entire reduction. -/
def Options (x y : Tm) := direct.Path x y ∨ exposed.Path x y

theorem Options.agree (l : Approx x y) (p : Options x t) (q : Options y u) (r : Approx u t) :
    Sync x y ∧ Sync u t := by
  rcases p with p|p <;> rcases q with q|q <;>
    apply bypassAgree l p q r <;> first | exact directBypass | exact exposedDecreasing.bypass

theorem Options.interval (p : Options x t) (q : Options x u)
    (i : Approx t y) (j : Approx y u) : Sync t y ∧ H t y := by
  have e := (Options.agree (.refl _ _) q p (approxTrans i j)).2.interval i j
  exact ⟨e,e.eqH⟩

end Rule

end RangeH.Marks.Clock
