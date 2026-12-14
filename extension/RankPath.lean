import extension.Rank

/- Bounded-rank head steps and descents terminate. The safety and
   readiness argument follows Appendix A of Peng, Hexagon 2612.01327v1. -/
namespace RangeH.Marks.Clock
open L

inductive Head : L → Rank → L → Prop where
  | beta (p r c b x) : Head (ap p (lam r c b) x) r (fire p r c b x)
  | left {p f g x r} : Head f r g → Head (ap p f x) r (ap p g x)

variable {a b d f g t u x y : L} {p q r : Rank} {n : Nat}

theorem Head.riseInv {z} (h : Head (rise p t) r z) :
    ∃ u, Head t r u ∧ z = rise p u := by
  cases t with
  | v | lam => cases h
  | ap q f a =>
    cases h with
    | beta =>
      refine ⟨_,.beta _ _ _ _ _,?_⟩
      simp only [fire,riseRise,joinAssoc]
    | left h => exact ⟨_,.left h,rfl⟩

theorem Head.liftInv {z s} (h : Head (liftL s t) r z) :
    ∃ u, Head t r u ∧ z = liftL s u := by
  induction t generalizing z with
  | v | lam => cases h
  | ap p f a ih =>
    cases f with
    | lam =>
      cases h with
      | beta => exact ⟨_,.beta _ _ _ _ _,(liftFire _ _ _ _ _ _).symm⟩
      | left h => cases h
    | v | ap =>
      cases h with
      | left h =>
        obtain ⟨_,k,rfl⟩ := ih h
        exact ⟨_,.left k,rfl⟩

inductive Move (n : Nat) : L → L → Prop where
  | left (p : Rank) (f a : L) : Move n f (ap p f a)
  | right (p : Rank) (f a : L) : Move n a (ap p f a)
  | under (p : Rank) (c : Bool) (b : L) : Move n b (lam p c b)
  | head {t : L} {r : Rank} {u : L} : Head t r u → height r < n → Move n u t

def Safe (n t) := Acc (Move n) t

theorem Safe.down (s : Safe n t) (h : Move n u t) : Safe n u := Acc.inv s h

theorem Safe.lift (h : Safe n t) (s) : Safe n (liftL s t) := by
  induction h generalizing s with
  | intro t _ ih =>
    constructor
    intro u k
    have hh {r} (p : Head (liftL s t) r u) (m : height r < n) :
        Safe n u := by
      obtain ⟨_,d,rfl⟩ := p.liftInv
      exact ih _ (.head d m) s
    cases t with
    | v => cases k with | head h m => exact hh h m
    | lam =>
      cases k with
      | under => exact ih _ (.under _ _ _) (s := inc s)
      | head h m => exact hh h m
    | ap =>
      cases k with
      | left => exact ih _ (.left _ _ _) s
      | right => exact ih _ (.right _ _ _) s
      | head h m => exact hh h m

theorem Safe.rise (h : Safe n t) (p) : Safe n (Clock.rise p t) := by
  induction h with
  | intro t s ih =>
    constructor
    intro u k
    have hh {r} (h : Head (Clock.rise p t) r u) (m : height r < n) : Safe n u := by
      obtain ⟨_,d,rfl⟩ := h.riseInv
      exact ih _ (.head d m)
    cases t with
    | v => cases k with | head h m => exact hh h m
    | lam =>
      cases k with
      | under => exact s _ (.under _ _ _)
      | head h m => exact hh h m
    | ap =>
      cases k with
      | left => exact s _ (.left _ _ _)
      | right => exact s _ (.right _ _ _)
      | head h m => exact hh h m

theorem Safe.var (n p i) : Safe n (v p i) := by
  constructor
  intro _ h
  cases h with | head h => cases h

theorem Safe.abs (h : Safe n b) (p c) : Safe n (lam p c b) := by
  constructor
  intro _ k
  cases k with
  | head k => cases k
  | under => exact h

theorem Safe.app (h : Safe n f) (a : Safe n x)
    (step : ∀ ⦃r u⦄, Head (ap p f x) r u → height r < n → Safe n u) : Safe n (ap p f x) := by
  constructor
  intro _ k
  cases k with
  | left => exact h
  | right => exact a
  | head k m => exact step k m

abbrev Args := List (Rank × L)

def call : Args → L → L
  | [], t => t
  | (p,a)::xs, t => call xs (ap p t a)

def Inputs (n : Nat) : Args → Prop
  | [] => True
  | (_,a)::xs => Safe n a ∧ Inputs n xs

private theorem peel {xs : Args} (s : Safe n (call xs f)) : Safe n f := by
  induction xs generalizing f with
  | nil => exact s
  | cons x xs ih =>
    cases x
    exact (ih s).down (.left _ _ _)

private theorem Head.call {r} (h : Head f r g) (xs) :
    Head (Clock.call xs f) r (Clock.call xs g) := by
  induction xs generalizing f g with
  | nil => exact h
  | cons x xs ih => cases x; exact ih (.left h)

/-- A step in a shorter prefix is also a step with all arguments present. -/
private theorem stackSafe {xs : Args} (h : Safe n f) (a : Inputs n xs)
    (step : ∀ ⦃r u⦄, Head (call xs f) r u → height r < n → Safe n u) :
    Safe n (call xs f) := by
  induction xs generalizing f with
  | nil => exact h
  | cons x xs ih =>
    cases x
    refine ih (h.app a.1 ?_) a.2 step
    intro r u d k
    exact peel (step (d.call xs) k)

private theorem stackHead {xs : Args} (h : Head (call xs f) r u) :
    (∃ g, Head f r g ∧ u = call xs g) ∨
    (∃ p x ys c b, xs = (p,x)::ys ∧ f = lam r c b ∧ u = call ys (fire p r c b x)) := by
  induction xs generalizing f with
  | nil => exact .inl ⟨_,h,rfl⟩
  | cons a xs ih =>
    cases a with | mk p x =>
    rcases ih (f := ap p f x) h with ⟨_,g,rfl⟩ | ⟨_,_,_,_,_,_,d,_⟩
    · cases g with
      | left k => exact .inl ⟨_,k,rfl⟩
      | beta => exact .inr ⟨_,_,_,_,_,rfl,rfl,rfl⟩
    cases d

def Ready (n : Nat) (t : L) :=
  ∀ s p xs, Inputs n xs → Safe n (call xs (rise p (liftL s t)))

theorem Ready.base (h : Ready n t) : Safe n t := by
  simpa only [call,liftId,riseZero] using h id zero [] trivial

theorem Ready.lift (h : Ready n t) (r) : Ready n (liftL r t) := by
  intro s p xs a
  rw [liftLift]
  exact h _ p xs a

theorem Ready.raise (h : Ready n t) (r) : Ready n (rise r t) := by
  intro s p xs a
  rw [liftRise,riseRise]
  exact h _ _ xs a

theorem Ready.var (n p i) : Ready n (v p i) := by
  intro s q xs a
  apply stackSafe (Safe.var _ _ _) a
  intro r u k _
  rcases stackHead (xs := xs) (f := v (join q p) (s i)) k with
    ⟨_,g,_⟩|⟨_,_,_,_,_,_,g,_⟩ <;> cases g

theorem Ready.app (h : Ready n f) (a : Safe n x) (p) : Ready n (ap p f x) := by
  intro s q xs d
  have k := h s zero ((join q p,liftL s x)::xs) ⟨a.lift _,d⟩
  rw [riseZero] at k
  exact k

theorem Ready.shift {s} (h : ∀ i, Ready n (s i)) : ∀ i, Ready n (shiftL s i)
  | 0 => .var _ _ _
  | i+1 => (h i).lift _

private theorem neutralOrInv {s} (h : ∀ i, Ready n (s i)) (t : L)
    (args : ∀ ⦃p f a⦄, t = ap p f a → Safe n (fill s f) ∧ Safe n (fill s a)) :
    Ready n (fill s t) ∨ ∀ ⦃r u⦄, Head (fill s t) r u →
      ∃ v, Head t r v ∧ u = fill s v := by
  induction t with
  | v p i => exact .inl ((h i).raise _)
  | lam => exact .inr fun _ _ k => by cases k
  | ap p f a ih =>
    obtain ⟨l,r⟩ := args rfl
    have below : ∀ ⦃p g b⦄, f = ap p g b → Safe n (fill s g) ∧ Safe n (fill s b) := by
      rintro _ _ _ rfl
      exact ⟨l.down (.left _ _ _),l.down (.right _ _ _)⟩
    cases f with
    | v q i => exact .inl (((h i).raise q).app r _)
    | lam =>
      right
      intro _ _ k
      cases k with
      | beta => exact ⟨_,.beta _ _ _ _ _,(fillFire _ _ _ _ _ _).symm⟩
      | left k => cases k
    | ap =>
      rcases ih below with i|i
      · exact .inl (i.app r _)
      right
      intro _ _ k
      cases k with
      | left k =>
        obtain ⟨_,g,rfl⟩ := i k
        exact ⟨_,.left g,rfl⟩

theorem Safe.subst (k : Safe n t) {s} (h : ∀ i, Ready n (s i)) : Safe n (fill s t) := by
  induction k generalizing s with
  | intro t _ ih =>
    cases t with
    | v p i => exact (h i).base.rise _
    | lam p c b => exact (ih _ (.under _ _ _) (Ready.shift h)).abs _ _
    | ap p f a =>
      have l := ih _ (.left _ _ _) h
      have d := ih _ (.right _ _ _) h
      rcases neutralOrInv h (ap p f a) (by rintro _ _ _ e; cases e; exact ⟨l,d⟩) with w|w
      · exact w.base
      apply Safe.app l d
      intro r u q m
      obtain ⟨_,g,rfl⟩ := w q
      exact ih _ (.head g m) h

private theorem tickHigh (c p) : height (tick c p) = height p + 1 := by
  cases c <;> simp [tick,height] <;> omega

private theorem joinHigh (p q) : height q ≤ height (join p q) := by
  simp only [height,join]
  omega

private theorem readyRaised (n : Nat) (i : Nat) :
    ∀ ⦃p t⦄, n ≤ i + height p → Safe n t → Ready n (rise p t) := by
  induction i using Nat.strongRecOn with
  | ind i outer =>
    have aux {t} (s : Safe n t) : ∀ p xs, n ≤ i + height p → Inputs n xs →
        Safe n (call xs (rise p t)) := by
      induction s with
      | intro t down ih =>
        intro p xs low args
        apply stackSafe ((show Safe n t from .intro _ down).rise p) args
        intro r u step lt
        rcases stackHead (f := rise p t) (xs := xs) step with
          ⟨_,d,rfl⟩|⟨q,x,ys,c,b,rfl,e,rfl⟩
        · obtain ⟨_,h,rfl⟩ := d.riseInv
          exact ih _ (.head h lt) p xs low args
        cases t with
        | v | ap => cases e
        | lam a k body =>
          change lam (join p a) k body = _ at e
          cases e
          have g : n ≤ (i-1) + height (tick c (join p a)) := by
            have le := joinHigh a p
            rw [joinComm a p] at le
            rw [tickHigh]
            omega
          have small : i-1 < i := by
            have le := joinHigh a p
            rw [joinComm a p] at le
            omega
          have j := outer (i-1) small g args.1
          have sb : Safe n b := down _ (.under _ _ _)
          have v : Safe n (plug b (rise (tick c (join p a)) x)) := by
            apply sb.subst
            intro z
            cases z with
            | zero => exact j
            | succ => exact .var _ _ _
          have z := outer (i-1) small
            (p := join q (tick c (join p a)))
            (Nat.le_trans g (Nat.add_le_add_left (joinHigh _ _) _)) v id zero ys args.2
          rw [liftId,riseZero] at z
          exact z
    intro p t low st r q xs a
    rw [liftRise,riseRise]
    exact aux (st.lift _) _ xs (Nat.le_trans low (Nat.add_le_add_left (joinHigh _ _) _)) a

theorem safeAll (n t) : Safe n t := by
  induction t with
  | v => exact .var _ _ _
  | lam _ _ _ ih => exact ih.abs _ _
  | ap _ _ _ ih ik =>
    have h := readyRaised n n (p := zero) (by omega) ih
    rw [riseZero] at h
    exact (h.app ik _).base

end RangeH.Marks.Clock
