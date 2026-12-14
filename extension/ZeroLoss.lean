import extension.Captured

/- A reduction has zero budget exactly when it changes only
   unsolvable subterms. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard

variable {t u x y : Tm} {p : Contraction} {k : Nat}

theorem Loss.zero (h : Loss t u k) (l : Twin t u) : k = 0 := by
  induction h with
  | stop => rfl
  | under s _ i =>
    cases l with
    | abs l => exact i l
    | erase e => exact (e s).elim
  | left s _ _ _ i =>
    cases l with
    | app l _ => exact i l
    | erase e => exact (e s).elim
  | right s _ _ _ i =>
    cases l with
    | app _ l => exact i l
    | erase e => exact (e s).elim
  | run s h k _ i =>
    obtain ⟨e,r,_⟩ := h.transport k (forgetTwin l) s
    have z := k.transport h (forgetTwin l.flip) (l.sol s)
    have := i (reciprocal r z.2.1)
    omega

theorem zeroLoss (h : Red t u) : Budget 0 t u ↔ Twin t u := by
  refine ⟨fun b => ?_,fun l => ⟨h,fun _ k => Nat.le_of_eq (k.zero l)⟩⟩
  induction t generalizing u with
  | v i =>
    have fixed {a u} (l : Red a u) (e : a = v i) : u = v i := by
      induction l with
      | refl => exact e
      | step k _ j => cases e; cases k; exact j rfl
    rw [fixed h rfl]
    exact .var _
  | lam t i =>
    by_cases s : Sol (lam t)
    · obtain ⟨_,rfl,l⟩ := splitLam h
      exact .abs (i l ⟨l,fun _ k => b.2 _ (.under s k)⟩)
    exact .erase s (fun _ g => s (g.back h))
  | ap f a i j =>
    by_cases s : Sol (ap f a)
    · obtain ⟨m,_,l⟩ := completeExists s
      obtain ⟨n,_,r⟩ := completeExists (s.fwd h)
      obtain ⟨_,le,d⟩ := l.project s h r
      have g : Complete (n+(m-n)) _ _ := Eq.mp
        (congrArg (fun k => Complete k _ _) (show m = n+(m-n) by omega)) l
      have z := b.2 _ (.run s g r (.stop _ _))
      obtain rfl : m = n := by omega
      obtain ⟨_,_,rfl,v,w⟩ := d rfl rfl
      exact .app (i v ⟨v,fun _ k => b.2 _ (.left s l r k)⟩)
        (j w ⟨w,fun _ k => b.2 _ (.right s l r k)⟩)
    exact .erase s (fun _ g => s (g.back h))

theorem Context.pair (C : Context) (l : Twin t u) : Twin (C.atTerm t) (C.atTerm u) := by
  induction C with
  | hole => exact l
  | abs _ i => exact .abs i
  | left _ _ i => exact .app i (.refl _ _)
  | right _ _ i => exact .app (.refl _ _) i

theorem Persistent.live (h : Persistent p) :
    Sol (ap (lam p.body) p.arg) ∧ Sol (inst p.body p.arg) := by
  have s : Sol (ap (lam p.body) p.arg) := by
    apply Classical.byContradiction
    intro k
    have z : Twin p.start p.finish := p.ctx.pair (.erase k (fun _ s => k (s.back (.beta _ _))))
    obtain ⟨_,g,l⟩ := h.2.2 0
    exact Nat.ne_of_gt g (l.zero z)
  exact ⟨s,s.fwd (.beta _ _)⟩

theorem Disagree.one {v} (d : Disagree x y u v)
    (e : (x = p.start ∧ u = p.finish) ∨ (y = p.start ∧ v = p.finish)) : Persistent p := by
  apply persistentOfUnlimited
  obtain ⟨l,i,j,r,w⟩ := d
  intro h
  apply w
  apply limitedAgreement l i j r
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl h
  exact .inr h

end RangeH.Marks.Clock
