import extension.TwoEventHistory

/- Sharpen the bounded-rank lemma of RankPath.lean (following
   Peng, Appendix A). Only crossing into an operand costs a unit.
   The second induction on pending arguments handles returns that
   spend no rank. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Operand
open RangeH.Marks.Clock.TwoEvent.History.L

def fuel (w : Word) := w.count 2

def height (r : Label) := fuel r.log

private theorem grow (p q) : height (cat p q) = height p + height q := by
  simp [height,fuel,cat]

private theorem push (p) : height (tick true p) = height p + 1 := by
  simp [height,fuel,tick]

private theorem flat (p) : height (tick false p) = height p := by
  simp [height,fuel,tick]

inductive Head : L → Label → L → Prop where
  | beta (p r b x) : Head (ap p (lam r b) x) r (fire p r b x)
  | left {p f g x r} : Head f r g → Head (ap p f x) r (ap p g x)

variable {a b d f g t u x y : L} {p q r : Label} {n : Nat}

private theorem Head.riseInv {z} (h : Head (rise p t) r z) :
    ∃ u, Head t r u ∧ z = rise p u := by
  cases t with
  | v | lam => cases h
  | ap q f a =>
    cases h with
    | beta =>
      refine ⟨_,.beta _ _ _ _,?_⟩
      simp only [fire,riseRise,catAssoc]
    | left h => exact ⟨_,.left h,rfl⟩

private theorem Head.liftInv {z s} (h : Head (liftL s t) r z) :
    ∃ u, Head t r u ∧ z = liftL s u := by
  induction t generalizing z with
  | v | lam => cases h
  | ap p f a ih =>
    cases f with
    | lam =>
      cases h with
      | beta => exact ⟨_,.beta _ _ _ _,(liftFire _ _ _ _ _).symm⟩
      | left h => cases h
    | v | ap =>
      cases h with
      | left h =>
        obtain ⟨_,k,rfl⟩ := ih h
        exact ⟨_,.left k,rfl⟩

inductive Move (n : Nat) : L → L → Prop where
  | left (p : Label) (f a : L) : Move n f (ap p f a)
  | right (p : Label) (f a : L) : Move n a (ap p f a)
  | under (p : Label) (b : L) : Move n b (lam p b)
  | head {t : L} {r : Label} {u : L} : Head t r u → height r < n → Move n u t

def Safe (n t) := Acc (Move n) t

private theorem Safe.down (s : Safe n t) (h : Move n u t) : Safe n u := Acc.inv s h

private theorem Safe.lift (h : Safe n t) (s) : Safe n (liftL s t) := by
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
      | under => exact ih _ (.under _ _) (s := inc s)
      | head h m => exact hh h m
    | ap =>
      cases k with
      | left => exact ih _ (.left _ _ _) s
      | right => exact ih _ (.right _ _ _) s
      | head h m => exact hh h m

private theorem Safe.rise (h : Safe n t) (p) : Safe n (History.rise p t) := by
  induction h with
  | intro t s ih =>
    constructor
    intro u k
    have hh {r} (h : Head (History.rise p t) r u) (m : height r < n) : Safe n u := by
      obtain ⟨_,d,rfl⟩ := h.riseInv
      exact ih _ (.head d m)
    cases t with
    | v => cases k with | head h m => exact hh h m
    | lam =>
      cases k with
      | under => exact s _ (.under _ _)
      | head h m => exact hh h m
    | ap =>
      cases k with
      | left => exact s _ (.left _ _ _)
      | right => exact s _ (.right _ _ _)
      | head h m => exact hh h m

private theorem Safe.var (n p i) : Safe n (v p i) := by
  constructor
  intro _ h
  cases h with | head h => cases h

private theorem Safe.abs (h : Safe n b) (p) : Safe n (lam p b) := by
  constructor
  intro _ k
  cases k with
  | head k => cases k
  | under => exact h

private theorem Safe.app (h : Safe n f) (a : Safe n x)
    (step : ∀ ⦃r u⦄, Head (ap p f x) r u → height r < n → Safe n u) : Safe n (ap p f x) := by
  constructor
  intro _ k
  cases k with
  | left => exact h
  | right => exact a
  | head k m => exact step k m

abbrev Args := List (Label × L)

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
    Head (Operand.call xs f) r (Operand.call xs g) := by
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
    (∃ p x ys b, xs = (p,x)::ys ∧ f = lam r b ∧ u = call ys (fire p r b x)) := by
  induction xs generalizing f with
  | nil => exact .inl ⟨_,h,rfl⟩
  | cons a xs ih =>
    cases a with | mk p x =>
    rcases ih (f := ap p f x) h with ⟨_,g,rfl⟩ | ⟨_,_,_,_,_,d,_⟩
    · cases g with
      | left k => exact .inl ⟨_,k,rfl⟩
      | beta => exact .inr ⟨_,_,_,_,rfl,rfl,rfl⟩
    cases d

def Ready (n : Nat) (t : L) :=
  ∀ s p xs, Inputs n xs → Safe n (call xs (rise p (liftL s t)))

private theorem Ready.base (h : Ready n t) : Safe n t := by
  simpa only [call,liftId,riseZero] using h id unit [] trivial

private theorem Ready.lift (h : Ready n t) (r) : Ready n (liftL r t) := by
  intro s p xs a
  rw [liftLift]
  exact h _ p xs a

private theorem Ready.raise (h : Ready n t) (r) : Ready n (rise r t) := by
  intro s p xs a
  rw [liftRise,riseRise]
  exact h _ _ xs a

private theorem Ready.var (n p i) : Ready n (v p i) := by
  intro s q xs a
  apply stackSafe (Safe.var _ _ _) a
  intro r u k _
  rcases stackHead (xs := xs) (f := v (cat q p) (s i)) k with
    ⟨_,g,_⟩|⟨_,_,_,_,_,g,_⟩ <;> cases g

private theorem Ready.app (h : Ready n f) (a : Safe n x) (p) : Ready n (ap p f x) := by
  intro s q xs d
  have k := h s unit ((cat q p,liftL s x)::xs) ⟨a.lift _,d⟩
  rw [riseZero] at k
  exact k

private theorem Ready.shift {s} (h : ∀ i, Ready n (s i)) : ∀ i, Ready n (shiftL s i)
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
      | beta => exact ⟨_,.beta _ _ _ _,(fillFire _ _ _ _ _).symm⟩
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

private theorem Safe.subst (k : Safe n t) {s} (h : ∀ i, Ready n (s i)) : Safe n (fill s t) := by
  induction k generalizing s with
  | intro t _ ih =>
    cases t with
    | v p i => exact (h i).base.rise _
    | lam p b => exact (ih _ (.under _ _) (Ready.shift h)).abs _
    | ap p f a =>
      have l := ih _ (.left _ _ _) h
      have d := ih _ (.right _ _ _) h
      rcases neutralOrInv h (ap p f a) (by rintro _ _ _ e; cases e; exact ⟨l,d⟩) with w|w
      · exact w.base
      apply Safe.app l d
      intro r u q m
      obtain ⟨_,g,rfl⟩ := w q
      exact ih _ (.head g m) h


private theorem readyStack (n : Nat) (i : Nat) :
    ∀ ⦃p t⦄, n ≤ i + height p → Safe n t → ∀ xs, Inputs n xs →
      Safe n (call xs (rise p t)) := by
  induction i using Nat.strongRecOn with
  | ind i outer =>
    intro p t low st xs inputs
    induction xs generalizing p t with
    | nil => exact st.rise _
    | cons z xs stack =>
      induction st with
      | intro t down ih =>
        apply stackSafe ((show Safe n t from .intro _ down).rise p) inputs
        intro r u step lt
        rcases stackHead (f := rise p t) (xs := z::xs) step with
          ⟨_,d,rfl⟩|⟨q,x,ys,b,e₀,e,rfl⟩
        · obtain ⟨_,h,rfl⟩ := d.riseInv
          exact ih _ (.head h lt)
        cases e₀
        cases t with
        | v | ap => cases e
        | lam a body =>
          change lam (cat p a) body = _ at e
          cases e
          rw [grow] at lt
          have small : i-1 < i := by omega
          have j : Ready n (rise (tick true (cat p a)) x) := by
            intro s d us args
            rw [liftRise,riseRise]
            refine outer (i-1) small ?_ (inputs.1.lift s) us args
            rw [grow,push,grow]
            omega
          have sb : Safe n b := down _ (.under _ _)
          have v : Safe n (plug b (rise (tick true (cat p a)) x)) := by
            apply sb.subst
            intro z
            cases z with
            | zero => exact j
            | succ => exact .var _ _ _
          apply stack (p := cat q (tick false (cat p a))) _ v inputs.2
          rw [grow,flat,grow]
          omega

theorem safe (n t) : Safe n t := by
  induction t with
  | v => exact .var _ _ _
  | lam _ _ ih => exact ih.abs _
  | ap p _ _ ih ik =>
    have h := readyStack n n (p := unit) (by omega) ih [(p,_)] ⟨ik,trivial⟩
    rwa [riseZero] at h

private def root : L → Label
  | .v p _ | .lam p _ | .ap p _ _ => p

private theorem high (p t) : height p ≤ height (root (rise p t)) := by
  cases t <;> simp only [rise,root,grow] <;> omega

private theorem bounds {w : Word} (h : Pop t w u) :
    height (root t) ≤ height (root u) ∧ fuel w ≤ height (root u) ∧
    ∀ p f x, t = ap p f x → height (root f) ≤ fuel w := by
  induction h with
  | beta p r b x =>
    refine ⟨Nat.le_trans ?_ (high _ _),Nat.le_trans ?_ (high _ _),?_⟩
    · simp [root,grow]
    · rw [grow,flat]; exact Nat.le_add_left _ _
    · intro _ _ _ e; cases e; exact Nat.le_refl _
  | more _ _ a b =>
    refine ⟨b.1,b.2.1,?_⟩
    intro _ _ _ e; cases e
    exact Nat.le_trans a.1 (b.2.2 _ _ _ rfl)

private theorem liftPath {w : Word} (h : Pop t w u) (lt : fuel w < n)
    (g : L → L) (e : ∀ ⦃a b r⦄, Head a r b → Head (g a) r (g b)) :
    Relation.TransGen (Move n) (g u) (g t) := by
  induction h generalizing g with
  | beta => exact .single (.head (e (.beta _ _ _ _)) lt)
  | @more f r l p a q b i j h k =>
    have m := Nat.lt_of_le_of_lt (Nat.le_trans (bounds i).2.1 ((bounds j).2.2 _ _ _ rfl)) lt
    exact (k lt g e).trans (h m (fun t => g (ap p t a)) (fun _ _ _ d => e (.left d)))

theorem path {w : Word} (h : Pop t w u) (lt : fuel w < n) :
    Relation.TransGen (Move n) u t := liftPath h lt id (fun _ _ _ d => d)

theorem size (w : Word) : fuel w ≤ w.length := List.count_le_length

end RangeH.Marks.Clock.TwoEvent.History.Operand
