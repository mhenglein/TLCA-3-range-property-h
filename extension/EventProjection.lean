import extension.RootEvent

/- Project root events through arbitrary finite reductions while
   preserving any bound on the ranks of contracted redexes. -/
namespace RangeH.Marks.Clock
open L

inductive P (n : Nat) : L → L → Prop where
  | var (p i) : P n (v p i) (v p i)
  | app {p f g a b} : P n f g → P n a b → P n (ap p f a) (ap p g b)
  | abs {r c b d} : P n b d → P n (lam r c b) (lam r c d)
  | beta {p r c b d x y} : height r < n → P n b d → P n x y →
      P n (ap p (lam r c b) x) (fire p r c d y)

inductive Flow (n : Nat) : L → L → Prop where
  | refl (t) : Flow n t t
  | step {t u v} : P n t u → Flow n u v → Flow n t v

variable {a b d f g t u x y z : L} {p q r : Rank} {m n : Nat}

theorem P.raw (h : P n x y) : Par x.raw y.raw := by
  induction h with
  | var => exact .var _
  | app _ _ i j => exact .ap i j
  | abs _ i => exact .lam i
  | beta _ _ _ i j => rw [rawFire]; exact .beta i j

theorem P.refl (n t) : P n t t := by
  induction t with
  | v => exact .var _ _
  | ap _ _ _ h k => exact .app h k
  | lam _ _ _ h => exact .abs h

theorem P.mono (h : P n x y) (le : n ≤ m) : P m x y := by
  induction h with
  | var => exact .var _ _
  | app _ _ h k => exact .app h k
  | abs _ h => exact .abs h
  | beta h _ _ i j => exact .beta (Nat.lt_of_lt_of_le h le) i j

theorem P.raise (h : P n t u) (p) : P n (rise p t) (rise p u) := by
  cases h with
  | var => exact .var _ _
  | app h k => exact .app h k
  | abs h => exact .abs h
  | beta h i j =>
    simp only [fire,riseRise,← joinAssoc]
    exact .beta h i j

theorem P.lift (h : P n t u) (s) : P n (liftL s t) (liftL s u) := by
  induction h generalizing s with
  | var => exact .var _ _
  | app _ _ h k => exact .app (h _) (k _)
  | abs _ h => exact .abs (h _)
  | beta h _ _ i j => rw [liftFire]; exact .beta h (i _) (j _)

theorem P.shift {s t} (h : ∀ i, P n (s i) (t i)) : ∀ i, P n (shiftL s i) (shiftL t i)
  | 0 => .var _ _
  | i+1 => (h i).lift _

theorem P.subst (h : P n a b) {s t} (e : ∀ i, P n (s i) (t i)) :
    P n (fill s a) (fill t b) := by
  induction h generalizing s t with
  | var => exact (e _).raise _
  | app _ _ i j => exact .app (i e) (j e)
  | abs _ i => exact .abs (i (P.shift e))
  | beta h _ _ i j => rw [fillFire]; exact .beta h (i (P.shift e)) (j e)

theorem P.fired (h : P n a b) (k : P n x y) (p r c) :
    P n (fire p r c a x) (fire p r c b y) := by
  apply P.raise
  apply h.subst
  intro i
  cases i with
  | zero => exact k.raise _
  | succ => exact .var _ _

theorem P.label {s t : Tm} (h : Par s t) (l : L) (e : l.raw = s) :
    ∃ n b, P n l b ∧ b.raw = t := by
  induction h generalizing l with
  | var =>
    cases l <;> simp only [L.raw] at e <;> cases e
    exact ⟨0,_,.var _ _,rfl⟩
  | ap _ _ i j =>
    cases l <;> simp only [L.raw] at e <;> cases e
    obtain ⟨a,_,p,rfl⟩ := i _ rfl
    obtain ⟨b,_,q,rfl⟩ := j _ rfl
    exact ⟨max a b,_,.app (p.mono (Nat.le_max_left ..)) (q.mono (Nat.le_max_right ..)),rfl⟩
  | lam _ i =>
    cases l <;> simp only [L.raw] at e <;> cases e
    obtain ⟨_,_,h,rfl⟩ := i _ rfl
    exact ⟨_,_,.abs h,rfl⟩
  | beta _ _ i j =>
    cases l with
    | v | lam => cases e
    | ap p f a =>
      cases f with
      | v | ap => cases e
      | lam r c b =>
        cases e
        obtain ⟨k,_,h,rfl⟩ := i b rfl
        obtain ⟨m,_,g,rfl⟩ := j a rfl
        exact ⟨height r + k + m + 1,_,.beta (by omega) (h.mono (by omega))
          (g.mono (by omega)),rawFire _ _ _ _ _⟩

theorem Flow.raw (h : Flow n x y) : Red x.raw y.raw := by
  induction h with
  | refl => exact .refl _
  | step p _ ih => exact .step p.raw ih

theorem Flow.mono (h : Flow n x y) (le : n ≤ m) : Flow m x y := by
  induction h with
  | refl => exact .refl _
  | step p _ ih => exact .step (p.mono le) ih

theorem Flow.label {s t : Tm} (h : Red s t) (l : L) (e : l.raw = s) :
    ∃ n b, Flow n l b ∧ b.raw = t := by
  induction h generalizing l with
  | refl => exact ⟨0,_,.refl _,e⟩
  | step h _ ih =>
    obtain ⟨k,b,g,i⟩ := P.label h l e
    obtain ⟨m,_,p,rfl⟩ := ih b i
    exact ⟨max k m,_,.step (g.mono (Nat.le_max_left ..)) (p.mono (Nat.le_max_right ..)),rfl⟩

theorem Pop.keep (h : Pop t r u) :
    ∀ ⦃p f a g b⦄, t = ap p f a → P n f g → P n a b →
      ∃ z, Pop (ap p g b) r z ∧ P n u z := by
  induction h with
  | beta =>
    rintro _ _ _ _ _ e h k
    cases e
    cases h with | abs h => exact ⟨_,.beta _ _ _ _ _,h.fired k _ _ _⟩
  | more d _ ih ik =>
    rintro _ _ _ _ _ e h k
    cases e
    cases h with
    | var | abs => cases d
    | app l s =>
      obtain ⟨_,m,j⟩ := ih rfl l s
      obtain ⟨_,a,b⟩ := ik rfl j k
      exact ⟨_,.more m a,b⟩
    | beta _ l s =>
      cases d with
      | beta => exact ik rfl (l.fired s _ _ _) k
      | more m => cases m

theorem Flow.abs {c} (h : Flow n (lam p c b) t) :
    ∃ a, t = lam p c a ∧ Flow n b a := by
  generalize e : lam p c b = x at h
  induction h generalizing b with
  | refl => cases e; exact ⟨_,rfl,.refl _⟩
  | step h _ ih =>
    cases e
    cases h with | abs h =>
    obtain ⟨_,rfl,k⟩ := ih rfl
    exact ⟨_,rfl,.step h k⟩

/-- Either a projected step disappears, at a rank below the bound,
    or the outer application survives throughout, with reductions
    on the two immediate subterms. -/
theorem Flow.project (h : Flow n t u) (k : Pop t r x) :
    (height r < n ∧ Flow n x u) ∨
    (∃ y, Pop u r y ∧ Flow n x y ∧
      ∀ ⦃p f a⦄, t = ap p f a →
        ∃ g b, u = ap p g b ∧ Flow n f g ∧ Flow n a b) := by
  induction h generalizing r x with
  | refl =>
    refine .inr ⟨_,k,.refl _,?_⟩
    rintro _ _ _ rfl
    exact ⟨_,_,rfl,.refl _,.refl _⟩
  | step h d ih =>
    cases h with
    | var | abs => cases k
    | app l s =>
      obtain ⟨_,a,b⟩ := k.keep rfl l s
      rcases ih a with ⟨i,j⟩ | ⟨_,m,j,g⟩
      · exact .inl ⟨i,.step b j⟩
      refine .inr ⟨_,m,.step b j,?_⟩
      intro _ _ _ e; cases e
      obtain ⟨_,_,rfl,p,q⟩ := g rfl
      exact ⟨_,_,rfl,.step l p,.step s q⟩
    | beta lt l s =>
      cases k with
      | beta => exact .inl ⟨lt,.step (l.fired s _ _ _) d⟩
      | more m => cases m

/-- A term whose operator can be reduced to a variable head.
    There can be root events before the spine is exposed. -/
inductive Spine : L → Prop where
  | var (p : Rank) (i : Nat) : Spine (v p i)
  | app {p : Rank} {f a : L} : Spine f → Spine (ap p f a)
  | earlier {t u : L} {r : Rank} : Pop t r u → Spine u → Spine t

theorem Spine.notAbs {c} (h : Spine (lam p c b)) : False := by
  cases h with | earlier d => cases d

theorem Spine.noOuter (s : Spine f) (h : Pop (ap p f x) r u) : False := by
  generalize e : ap p f x = t at h
  induction h generalizing f p x with
  | beta => cases e; exact s.notAbs
  | more d _ j k =>
    cases e
    cases s with
    | var => cases d
    | app a => exact j a rfl
    | earlier g l => obtain ⟨rfl,rfl⟩ := d.unique g; exact k l rfl

theorem Spine.step (s : Spine t) (h : P n t u) : Spine u := by
  induction s generalizing u with
  | var => cases h; exact .var _ _
  | app s ih =>
    cases h with
    | app p => exact .app (ih p)
    | beta => exact s.notAbs.elim
  | earlier p _ ih =>
    cases h with
    | var | abs => cases p
    | app l r =>
      obtain ⟨_,e,d⟩ := p.keep rfl l r
      exact .earlier e (ih d)
    | beta _ l r =>
      cases p with
      | beta => exact ih (l.fired r _ _ _)
      | more k => cases k

theorem Spine.flow (s : Spine t) (h : Flow n t u) : Spine u := by
  induction h with
  | refl => exact s
  | step p _ i => exact i (s.step p)

theorem Flow.spine (h : Flow n (ap p f a) u) (s : Spine f) :
    ∃ g b, u = ap p g b ∧ Flow n f g ∧ Flow n a b := by
  generalize e : ap p f a = t at h
  induction h generalizing f a with
  | refl => cases e; exact ⟨_,_,rfl,.refl _,.refl _⟩
  | step h _ ih =>
    cases e
    cases h with
    | app h k =>
      obtain ⟨_,_,rfl,l,d⟩ := ih (s.step h) rfl
      exact ⟨_,_,rfl,.step h l,.step k d⟩
    | beta => exact s.notAbs.elim

inductive Stop : L → Prop where
  | var (p : Rank) (i : Nat) : Stop (v p i)
  | app {p : Rank} {f a : L} : Spine f → Stop (ap p f a)
  | abs (p : Rank) (c : Bool) (b : L) : Stop (lam p c b)

inductive Run : L → List Rank → Prop where
  | stop {t : L} : Stop t → Run t []
  | next {t u : L} {r : Rank} {rs : List Rank} : Pop t r u → Run u rs → Run t (r::rs)

theorem Stop.noPop (h : Stop t) (d : Pop t r u) : False := by
  cases h with
  | var => cases d
  | app s => exact s.noOuter d
  | abs => cases d

theorem Stop.flow (h : Stop t) (g : Flow n t u) : Stop u := by
  cases h with
  | var =>
    generalize e : L.v _ _ = t at g
    induction g with
    | refl => cases e; exact .var _ _
    | step k _ ih => cases e; cases k; exact ih rfl
  | app s =>
    obtain ⟨_,_,rfl,p,_⟩ := g.spine s
    exact .app (s.flow p)
  | abs => obtain ⟨_,rfl,_⟩ := g.abs; exact .abs _ _ _

private theorem expose (h : EvalN t.raw [] n) : ∃ rs, Run t rs := by
  have aux (k : Nat) (u : L) (xs) (e : EvalN u.raw xs k) :
      Stop u ∨ ∃ r v m, Pop u r v ∧ EvalN v.raw xs m ∧ m < k := by
    induction k using Nat.strongRecOn generalizing u xs with
    | ind k ih =>
      cases u with
      | v => exact .inl (.var _ _)
      | lam => exact .inl (.abs _ _ _)
      | ap p f a =>
        cases e with
        | @app _ _ _ m d =>
          rcases ih m (Nat.lt_succ_self _) f _ d with s|⟨r,g,j,i,l,lt⟩
          · cases s with
            | var => exact .inl (.app (.var _ _))
            | app s => exact .inl (.app (.app s))
            | abs =>
              cases d with
              | @pop _ _ _ j d =>
                right
                refine ⟨_,_,j,.beta _ _ _ _ _,?_,?_⟩
                · rw [rawFire]; exact d
                omega
          rcases ih (j+1) (by omega) (ap p g a) xs (.app l) with s|⟨_,_,_,e,h,le⟩
          · cases s with
            | app s => exact .inl (.app (.earlier i s))
          exact .inr ⟨_,_,_,.more i e,h,by omega⟩
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    rcases aux n t [] h with s|⟨_,_,_,d,e,k⟩
    · exact ⟨_,.stop s⟩
    obtain ⟨_,g⟩ := ih _ k e
    exact ⟨_,.next d g⟩

theorem runExists (s : Sol t.raw) : ∃ rs, Run t rs := by
  obtain ⟨_,h⟩ := s.toN
  exact expose h

end RangeH.Marks.Clock
