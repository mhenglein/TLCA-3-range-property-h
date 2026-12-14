import extension.Frames

/- The three cases share one rule, so they may be used in any order.
   A call to a supplied abstraction has zero charge when that call
   belongs to the same rule and returns a lambda. -/
namespace RangeH.Marks.Clock
open Tm Frontier
namespace Rule

def Offers (c : Kind) (x : Tm) :=
  c = .plain ∨ (¬ Sol x) ∨
  ∃ b, x = lam (lam b) ∧ Frame (if c = .self then .self else .plain) 0 (lam b)

variable {c : Kind} {x y f a b d t u : Tm} {n : Nat} {s : Env} {r : Nat → Nat}

theorem Offers.step (h : Offers c x) (p : Par x y) : Offers c y := by
  rcases h with e|e|⟨b,rfl,l⟩
  · exact .inl e
  · exact .inr (.inl fun w => e (w.back p.red))
  cases p with | lam p =>
  cases p with | lam p =>
  exact .inr (.inr ⟨_,rfl,l.step (.lam p)⟩)

theorem Offers.prune (h : Offers c x) (p : Approx y x) : Offers c y := by
  by_cases k : Sol y
  · rcases h with e|e|⟨b,rfl,l⟩
    · exact .inl e
    · exact (e (p.sol k)).elim
    cases p with
    | erase e => exact (e k).elim
    | abs p =>
      cases p with
      | erase e => cases k with | under k => exact (e k).elim
      | abs p => exact .inr (.inr ⟨_,rfl,l.prune (.abs p)⟩)
  exact .inr (.inl k)

theorem Offers.subst (h : Offers c x) (s) : Offers c (sub s x) := by
  rcases h with e|e|⟨b,rfl,l⟩
  · exact .inl e
  · exact .inr (.inl fun w => e (Sol.pull w))
  exact .inr (.inr ⟨_,rfl,l.outside s⟩)

theorem Offers.wk (h : Offers c x) : Offers c (RangeH.wk x) := by
  rw [← sub_id (RangeH.wk x),RangeH.wk,sub_ren]
  exact h.subst _

def frames : Rule where
  use := fun b x => ∃ c, Frame c 0 b ∧ Offers c x
  step := by
    rintro _ _ _ _ ⟨c,h,i⟩ p q
    exact ⟨c,h.step p,i.step q⟩
  subst := by
    rintro _ _ ⟨c,h,i⟩ s
    exact ⟨c,h.outside s,i.subst s⟩

theorem framesDown : frames.Down := by
  rintro _ _ _ _ a b _ ⟨c,f,h⟩
  exact ⟨c,f.prune a,h.prune b⟩

theorem Offers.again (h : Offers .self x) (p : Approx y x) :
    frames.depth (ap x y) ≤ frames.depth x := by
  by_cases s : Sol (ap x y)
  · have l := depthMono framesDown p
    have o := h.prune p
    rcases h with e|e|⟨b,rfl,f⟩
    · cases e
    · exact (e s.left).elim
    have k : frames.Free (lam (lam b)) y := .hit ⟨.self,f,o⟩ rfl
    rw [depthFree s k,Nat.max_eq_left l]
    exact Nat.le_refl _
  rw [depthZero _ s]; omega

theorem Offers.call (h : Offers .apply x) (y) :
    frames.depth (ap x y) ≤ max (frames.depth x) (frames.depth y) := by
  by_cases s : Sol (ap x y)
  · rcases h with e|e|⟨b,rfl,f⟩
    · cases e
    · exact (e s.left).elim
    have k : frames.Free (lam (lam b)) y := .hit ⟨.plain,f,.inl rfl⟩ rfl
    exact Nat.le_of_eq (depthFree s k)
  rw [depthZero _ s]; omega

theorem Frame.bound (h : Frame c n x) (o : Offers c (s n))
    (l : ∀ i, i < n → s i = v i) (r : Nat → Nat) (e : ∀ i, i ≠ n → s i = v (r i)) :
    frames.depth (sub s x) ≤ max (frames.depth x) (frames.depth (s n)) := by
  induction h generalizing s r with
  | @idle n x h =>
    have j := depthMono framesDown (forgetTwin (h.change r e))
    have := depthRename frames r x
    omega
  | slot => exact Nat.le_max_right _ _
  | @abs n b _ i =>
    rw [sub,depth,depth]
    have a : ∀ i, i < n+1 → up s i = v i := by
      intro k u
      cases k with
      | zero => rfl
      | succ k =>
        change wk (s k) = _
        rw [l k (Nat.lt_of_succ_lt_succ u)]
        rfl
    have d : ∀ i, i ≠ n+1 → up s i = v (inc r i) := by
      intro k u
      cases k with
      | zero => rfl
      | succ k =>
        change wk (s k) = _
        rw [e k (Nat.succ_ne_succ_iff.mp u)]
        rfl
    have j := i (s := up s) o.wk a _ d
    have u : frames.depth (up s (n+1)) ≤ frames.depth (s n) := depthRename _ _ _
    omega
  | app h _ _ i j =>
    rw [sub,depthNeu _ _ (h.subst l).neutral,depthNeu _ _ h.neutral]
    have := i o l r e
    have := j o l r e
    omega
  | @copy n x a p =>
    subst c
    have k : Approx (sub s x) (s n) := p.mapSub (s := s) (r := s) (fun _ => .refl _ _)
    exact Nat.le_trans (o.again k) (Nat.le_max_right _ _)
  | @call n x a _ i =>
    subst c
    have b := i o l r e
    have w := o.call (sub s x)
    rw [sub,sub,depthNeu _ _ (.var _)]
    omega

theorem framesBounded : frames.Bounded := by
  rintro b x ⟨c,f,o⟩
  exact f.bound (s := push x v) o (fun i h => by omega) Nat.pred
    (fun i e => by cases i <;> first | rfl | contradiction)

theorem framesAgree (l : Approx x y) (p : Red x t) (q : Red y u) (r : Approx u t)
    (e : frames.Path x t ∨ frames.Path y u) : Sync x y ∧ Sync u t :=
  either framesDown framesBounded l p q r e

end Rule

end RangeH.Marks.Clock
