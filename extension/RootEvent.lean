import extension.RankPath

/- One event runs the operator just far enough to fire the outer
   application. Its rank bounds the ranks spent exposing the binder. -/
namespace RangeH.Marks.Clock
open L

inductive Pop : L → Rank → L → Prop where
  | beta (p r c b x) : Pop (ap p (lam r c b) x) r (fire p r c b x)
  | more {f r g p a q u} : Pop f r g → Pop (ap p g a) q u → Pop (ap p f a) q u

variable {a b d f g t u x y : L} {p q r : Rank} {n : Nat}

theorem Pop.source (h : Pop t r u) : ∃ p f a, t = ap p f a := by
  cases h <;> exact ⟨_,_,_,rfl⟩

theorem Pop.unique (h : Pop t r u) (k : Pop t q y) : q = r ∧ y = u := by
  induction h generalizing q y with
  | beta =>
    cases k with
    | beta => exact ⟨rfl,rfl⟩
    | more l => cases l
  | more h _ ih ik =>
    cases k with
    | beta => cases h
    | more l m =>
      obtain ⟨rfl,rfl⟩ := ih l
      exact ik m

theorem Pop.red (h : Pop t r u) : Red t.raw u.raw := by
  induction h with
  | beta => rw [rawFire]; exact .beta _ _
  | more _ _ a b => exact a.apL.trans b

private theorem firstLe (p q) : height p ≤ height (join p q) := by
  simp only [join,height]; omega

private theorem secondLe (p q) : height q ≤ height (join p q) := by
  rw [joinComm]
  exact firstLe _ _

private theorem riseHigh (p t) : height p ≤ height (root (rise p t)) := by
  cases t <;> exact firstLe _ _

theorem Pop.bounds (h : Pop t r u) :
    height (root t) ≤ height (root u) ∧ height r < height (root u) ∧
    ∀ p f x, t = ap p f x → height (root f) ≤ height r := by
  induction h with
  | beta p r c b x =>
    refine ⟨Nat.le_trans (firstLe _ _) (riseHigh _ _),?_,?_⟩
    · apply Nat.lt_of_lt_of_le _ (Nat.le_trans (secondLe _ _) (riseHigh _ _))
      cases c <;> simp [tick,height] <;> omega
    · intro _ _ _ e; cases e; exact Nat.le_refl _
  | more _ _ a b =>
    refine ⟨b.1,b.2.1,?_⟩
    intro _ _ _ e; cases e
    exact Nat.le_trans a.1 (b.2.2 _ _ _ rfl)

private theorem Pop.liftPath (h : Pop t r u) (lt : height r < n)
    (g : L → L) (e : ∀ ⦃a b r⦄, Head a r b → Head (g a) r (g b)) :
    Relation.TransGen (Move n) (g u) (g t) := by
  induction h generalizing g with
  | beta => exact .single (.head (e (.beta _ _ _ _ _)) lt)
  | @more f r l p a q b i j h k =>
    have m := Nat.lt_trans (Nat.lt_of_lt_of_le i.bounds.2.1 (j.bounds.2.2 _ _ _ rfl)) lt
    exact (k lt g e).trans (h m (fun t => g (ap p t a)) (fun _ _ _ d => e (.left d)))

theorem Pop.path (h : Pop t r u) (lt : height r < n) :
    Relation.TransGen (Move n) u t := h.liftPath lt id (fun _ _ _ d => d)

end RangeH.Marks.Clock
