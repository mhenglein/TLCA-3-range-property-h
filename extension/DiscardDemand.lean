import extension.DemandPaths

/- After exposing an operator, substitute bottom for a dispensable
   argument in the common pruning. In the terminating path it
   suffices to descend under the binder and renumber the variables. -/
namespace RangeH.Marks.Clock
open L Frontier
namespace Events

variable {x y z t u v f g a b w : L} {m n i j : Nat} {p q r : Rank} {c : Mode}
  {rs ps : List Rank}

theorem exposeLambda (e : Pop x r y) :
    ∀ ⦃p f a⦄, x = ap p f a →
      ∃ rs c b, Run f rs ∧ state f rs.length = lam r c b ∧ y = fire p r c b a := by
  induction e with
  | beta =>
    rintro _ _ _ h
    cases h
    exact ⟨_,_,_,.stop (.abs ..),rfl,rfl⟩
  | more l _ _ ih =>
    rintro _ _ _ h
    cases h
    obtain ⟨_,_,_,w,d,k⟩ := ih rfl
    exact ⟨_,_,_,.next l w,by rw [List.length_cons,after l,d],k⟩

private theorem fillFresh (b : L) (s) : fill (fun i => fresh (s i)) b = liftL s b := by
  have h := fillLift b fresh s
  rw [fillId] at h
  exact h.symm

private theorem forgetArg (h : Link Eq x y) :
    Link Eq (fire p r c x (mark bot)) (rise (join p (tick c r)) (liftL Nat.pred y)) := by
  rw [fire,← fillFresh]
  apply Link.raise stableEq _ rfl
  apply Link.subst stableEq h
  intro i
  cases i with
  | zero =>
    apply Link.erase
    change ¬ Sol (rise _ (mark bot)).raw
    simpa only [rawRise,rawMark] using not_sol_bot
  | succ => exact .var _ rfl

theorem discard (h : Shadow id (lam r c b) t) (s : Sol (.lam b.raw))
    (e : Sync (.ap (.lam b.raw) bot) (.ap (.lam b.raw) a.raw)) (p : Rank) :
    ∃ u, Skip m u t ∧ Shadow id (fire p r c b a) u := by
  obtain ⟨z,l,w,k⟩ := h
  have live : Sol z.raw := (Sync.eqH k).symm.sol s
  cases l with
  | erase g => exact (g live).elim
  | @abs q r c x b e' i =>
    cases w with
    | erase g => exact (g live).elim
    | abs _ j =>
      cases e'.1
      refine ⟨_,⟨_,Nat.pred,join p (tick c r),.under ..,rfl⟩,fire p r c x (mark bot),?_,
        forgetArg j,?_⟩
      · exact Link.fired stableEq rfl rfl i (.erase (by simpa only [rawMark] using not_sol_bot))
          e'.2
      have g := (Sync.app k (Shape.abs i.raw) (.refl bot) (.refl _ _)).trans e
      have d := (Paired.beta (pairRefl i.raw) (pairRefl (blank a.raw))).sync.mp g
      simpa only [id,rawFire,rawMark] using d

theorem skipHigh (l : Link Eq (ap p f a) t) (s : Sol (ap p f a).raw)
    (e : Pop (ap p f a) r y) (h : ¬ Charge m (ap p f a)) (ni : ¬ H f.raw ident)
    (ih : ∀ u, Relation.TransGen (Skip m) u t → Advance m u) :
    ∃ u, Relation.TransGen (Skip m) u t ∧ Shadow id y u := by
  cases l with
  | erase z => exact (z s).elim
  | @app _ q _ g _ v _ w _ =>
    obtain ⟨rs,c,b,d,k,rfl⟩ := exposeLambda e rfl
    have erase : Sync (.ap f.raw bot) (.ap f.raw a.raw) :=
      Classical.byContradiction fun z => h ⟨_,_,.here ..,_,_,rfl,ni,z⟩
    have quiet (i) (a : i < rs.length) : Quiet m (state f i) := by
      rintro r _ ⟨_,_,n,e⟩
      change m ≤ height (score f i) at r
      exact h ⟨_,_,.inner d a r n,e⟩
    have move : Relation.TransGen (Skip m) g (ap q g v) := .single (.direct (.left ..))
    obtain ⟨_,down,shadow⟩ := quietRun w s.left d quiet (fun _ j => ih _ (j.prepend move))
    have red := located d (Nat.le_refl _)
    rw [k] at red shadow
    obtain ⟨_,z,u⟩ := discard (m := m) shadow (s.left.fwd red)
      (demandRight .hole (blank _) (.eq red.eqH.symm) erase) p
    exact ⟨_,(Relation.TransGen.single z).trans (down.prepend move),u⟩


theorem advance (m : Nat) (t : L) : Advance m t := by
  have safe := Acc.transGen (skipAccessible m t)
  induction safe with
  | intro t _ ih =>
    intro x rs l s d pos q
    obtain ⟨_,p⟩ := get d pos
    rw [state] at p
    by_cases b : height (score x 0) < m
    · obtain ⟨_,_,e,rfl,w⟩ := Link.pop stableEq l s p
      exact ⟨1,_,Nat.zero_lt_succ _,pos,skipHops (hops (e.path b)),
        by rw [after p,state]; exact ⟨_,identical _,w,.refl _⟩⟩
    have high := Nat.le_of_not_gt b
    obtain ⟨o,f,a,rfl⟩ := p.source
    by_cases i : H f.raw ident
    · obtain ⟨j,u,h,r,k⟩ := bypass (identityIff.mp i) d
      cases l with
      | erase w => exact (w s).elim
      | @app _ _ _ _ _ b _ _ w =>
        refine ⟨_,rise u b,h,r,.single ⟨_,id,u,.right ..,by rw [liftId]⟩,?_⟩
        rw [k]
        exact ⟨_,identical _,Link.raise stableEq w rfl,.refl _⟩
    have a' : ¬ IdentityCall (ap o f a).raw := by
      rintro ⟨_,_,e,g⟩
      cases e
      exact i g
    obtain ⟨_,u,z⟩ := skipHigh l s p (q high a') i ih
    exact ⟨1,_,Nat.zero_lt_succ _,pos,u,by rw [after p,state]; exact z⟩

end Events

end RangeH.Marks.Clock
