import extension.EventProjection

/- An erased subtree can have different labels as well as different
   syntax. Only live head events need to agree. -/
namespace RangeH.Marks.Clock
open L Frontier

def Skew (d : Nat) (p q : Rank) := p.l ≤ q.l + d ∧ q.r ≤ p.r + d

structure Stable (R : Rank → Rank → Prop) : Prop where
  same (p) : R p p
  sup : ∀ {a b p q}, R a b → R p q → R (join a p) (join b q)
  next : ∀ {p q}, R p q → ∀ c : Bool, R (tick (some c) p) (tick (some c) q)

theorem stableEq : Stable Eq :=
  ⟨fun _ => rfl,by rintro _ _ _ _ rfl rfl; rfl,by rintro _ _ rfl _; rfl⟩

theorem skewStable (d) : Stable (Skew d) := by
  constructor
  · intro p; unfold Skew; omega
  · intro a b p q e f; simp only [Skew,join] at *; omega
  · intro p q e c; cases c <;> simp [Skew,tick] at * <;> omega

/-- A comparison admits a mode when it survives that increment.
    Automatic increments need only be used at zero slack. -/
def Allows (R : Rank → Rank → Prop) (c : Mode) :=
  ∀ ⦃p q⦄, R p q → R (tick c p) (tick c q)

theorem Stable.fixed {R} (h : Stable R) (c : Bool) : Allows R (some c) :=
  fun _ _ e => h.next e c

theorem autoEq : Allows Eq none := by rintro _ _ rfl; rfl

theorem autoSkew : Allows (Skew 0) none := by
  intro p q e
  simp [Skew,tick] at *
  split <;> split <;> simp <;> omega

inductive Link (R : Rank → Rank → Prop) : L → L → Prop where
  | var {p q} (i) : R p q → Link R (v p i) (v q i)
  | app {p q f g x y} : R p q → Link R f g → Link R x y → Link R (ap p f x) (ap q g y)
  | abs {p q c b d} : R p q ∧ Allows R c → Link R b d → Link R (lam p c b) (lam q c d)
  | erase {x y} : (¬ Sol x.raw) → Link R x y

variable {R : Rank → Rank → Prop} {a b f g t u x y z : L} {p q r : Rank} {m n : Nat}

theorem Link.raw (h : Link R x y) : Approx x.raw y.raw := by
  induction h with
  | var => exact .var _
  | abs _ _ i => exact .abs i
  | app _ _ _ i j => exact .app i j
  | erase h => exact .erase h (by simp)

theorem linkMark {s t : Tm} (h : Approx s t) : Link Eq (mark s) (mark t) := by
  induction h with
  | var => exact .var _ rfl
  | abs _ i => exact .abs ⟨rfl,stableEq.fixed true⟩ i
  | app _ _ i j => exact .app rfl i j
  | erase h => exact .erase (by simpa only [rawMark])

theorem Link.raise (s : Stable R) (h : Link R x y) (e : R p q) :
    Link R (rise p x) (rise q y) := by
  cases h with
  | var _ h => exact .var _ (s.sup e h)
  | abs h k => exact .abs ⟨s.sup e h.1,h.2⟩ k
  | app h i j => exact .app (s.sup e h) i j
  | erase h => exact .erase (by simpa only [rawRise])

theorem Link.lift (h : Link R x y) (r) : Link R (liftL r x) (liftL r y) := by
  induction h generalizing r with
  | var _ h => exact .var _ h
  | abs h _ i => exact .abs h (i _)
  | app h _ _ i j => exact .app h (i _) (j _)
  | erase h => exact .erase (by rw [rawLift]; exact fun k => h (Sol.pullRen k))

theorem Link.shift (s : Stable R) {u v} (h : ∀ i, Link R (u i) (v i)) :
    ∀ i, Link R (shiftL u i) (shiftL v i)
  | 0 => .var _ (s.same _)
  | i+1 => (h i).lift _

theorem Link.subst (s : Stable R) (h : Link R a b) {u v}
    (e : ∀ i, Link R (u i) (v i)) : Link R (fill u a) (fill v b) := by
  induction h generalizing u v with
  | var i h => exact Link.raise s (e i) h
  | abs h _ i => exact .abs h (i (Link.shift s e))
  | app h _ _ i j => exact .app h (i e) (j e)
  | erase h => exact .erase (by rw [rawFill]; exact fun k => h (Sol.pull k))

theorem Link.fired {d} (s : Stable R) (l : R p q) (e : R r d)
    (h : Link R a b) (k : Link R x y) {c} (allow : Allows R c) :
    Link R (fire p r c a x) (fire q d c b y) := by
  apply Link.raise s _ (s.sup l (allow e))
  apply Link.subst s h
  intro i
  cases i with
  | zero => exact Link.raise s k (allow e)
  | succ => exact .var _ (s.same _)

theorem Link.pop (s : Stable R) (h : Link R x y) (a : Sol x.raw)
    (p : Pop x r u) : ∃ q z, Pop y q z ∧ R r q ∧ Link R u z := by
  induction p generalizing y with
  | beta =>
    cases h with
    | erase h => exact (h a).elim
    | app h b x =>
      cases b with
      | erase u => exact (u a.left).elim
      | abs e k => exact ⟨_,_,.beta _ _ _ _ _,e.1,Link.fired s h e.1 k x e.2⟩
  | more l _ ih ik =>
    cases h with
    | erase h => exact (h a).elim
    | app h b x =>
      obtain ⟨_,_,d,_,e⟩ := ih b a.left
      obtain ⟨_,_,q,k,j⟩ := ik (.app h e x) (a.fwd l.red.apL)
      exact ⟨_,_,.more d q,k,j⟩

theorem Link.spine (s : Stable R) (h : Link R x y) (a : Sol x.raw)
    (d : Spine x) : Spine y := by
  induction d generalizing y with
  | var =>
    cases h with
    | erase h => exact (h a).elim
    | var => exact .var _ _
  | app _ ih =>
    cases h with
    | erase h => exact (h a).elim
    | app _ d => exact .app (ih d a.left)
  | earlier l _ ih =>
    obtain ⟨_,_,p,_,e⟩ := Link.pop s h a l
    exact .earlier p (ih e (a.fwd l.red))

theorem Link.stop (s : Stable R) (h : Link R x y) (a : Sol x.raw) (d : Stop x) : Stop y := by
  cases d with
  | var =>
    cases h with
    | erase h => exact (h a).elim
    | var => exact .var _ _
  | app k =>
    cases h with
    | erase h => exact (h a).elim
    | app _ d => exact .app (Link.spine s d a.left k)
  | abs =>
    cases h with
    | erase h => exact (h a).elim
    | abs => exact .abs _ _ _

inductive Rows (R : Rank → Rank → Prop) : List Rank → List Rank → Prop where
  | nil : Rows R [] []
  | cons {p q : Rank} {ps qs} : R p q → Rows R ps qs → Rows R (p::ps) (q::qs)

theorem Link.run (s : Stable R) (h : Link R x y) (a : Sol x.raw) {rs}
    (d : Run x rs) : ∃ qs, Run y qs ∧ Rows R rs qs := by
  induction d generalizing y with
  | stop d => exact ⟨_,.stop (Link.stop s h a d),.nil⟩
  | next l _ ih =>
    obtain ⟨_,_,p,k,e⟩ := Link.pop s h a l
    obtain ⟨_,u,m⟩ := ih e (a.fwd l.red)
    exact ⟨_,.next p u,.cons k m⟩

theorem Link.equalRun (h : Link Eq x y) (a : Sol x.raw) {rs}
    (d : Run x rs) : Run y rs := by
  obtain ⟨qs,e,f⟩ := Link.run stableEq h a d
  have eq : ∀ {u v}, Rows Eq u v → u = v := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h _ i => rw [h,i]
  rw [eq f]
  exact e

def Plain : L → Prop
  | v _ _ => True
  | ap _ f x => Plain f ∧ Plain x
  | lam _ c b => c = true ∧ Plain b

theorem plainMark (t) : Plain (mark t) := by induction t <;> simp_all [Plain,mark]

theorem Plain.lift (h : Plain t) (s) : Plain (liftL s t) := by
  induction t generalizing s with
  | v => trivial
  | ap _ _ _ i j => exact ⟨i h.1 _,j h.2 _⟩
  | lam _ _ _ i => exact ⟨h.1,i h.2 _⟩

theorem Plain.raise (h : Plain t) (p) : Plain (rise p t) := by cases t <;> exact h

theorem Plain.subst (h : Plain t) {s} (a : ∀ i, Plain (s i)) : Plain (fill s t) := by
  induction t generalizing s with
  | v => exact (a _).raise _
  | ap _ _ _ i j => exact ⟨i h.1 a,j h.2 a⟩
  | lam _ _ _ i =>
    refine ⟨h.1,i h.2 ?_⟩
    intro k
    cases k with
    | zero => trivial
    | succ k => exact (a k).lift _

theorem P.plain (p : P n x y) (a : Plain x) : Plain y := by
  induction p with
  | var => trivial
  | abs _ i => exact ⟨a.1,i a.2⟩
  | app _ _ i j => exact ⟨i a.1,j a.2⟩
  | beta _ _ _ i j =>
    apply Plain.raise
    apply (i a.1.2).subst
    intro k
    cases k with
    | zero => exact (j a.2).raise _
    | succ => trivial

theorem Flow.plain (p : Flow n x y) (a : Plain x) : Plain y := by
  induction p with
  | refl => exact a
  | step p _ i => exact i (p.plain a)

private theorem slack (p q) : ∃ d, Skew d p q := by
  exact ⟨p.l+q.r,by unfold Skew; omega⟩

theorem Skew.widen (h : Skew m p q) (d : m ≤ n) : Skew n p q := by
  unfold Skew at *; omega

def Static : L → Prop
  | v _ _ => True
  | ap _ f x => Static f ∧ Static x
  | lam _ c b => c.isSome ∧ Static b

theorem Plain.static (h : Plain t) : Static t := by
  induction t with
  | v => trivial
  | lam _ _ _ ih => exact ⟨by simp [h.1], ih h.2⟩
  | ap _ _ _ i j => exact ⟨i h.1, j h.2⟩

theorem Link.widen (h : Link (Skew m) x y) (d : m ≤ n) (a : Static x) : Link (Skew n) x y := by
  have aux {p q} (e : Skew m p q) : Skew n p q := by unfold Skew at *; omega
  induction h with
  | var _ h => exact .var _ (aux h)
  | @abs p q c b f h _ i =>
    cases c with
    | none => cases a.1
    | some c => exact .abs ⟨aux h.1,(skewStable n).fixed c⟩ (i a.2)
  | app h _ _ i j => exact .app (aux h) (i a.1) (j a.2)
  | erase h => exact .erase h

theorem linkPlain (h : Approx x.raw y.raw) (a : Plain x) (b : Plain y) :
    ∃ d, Link (Skew d) x y := by
  generalize e : x.raw = l at h
  generalize g : y.raw = t at h
  induction h generalizing x y with
  | erase h => exact ⟨0,.erase (e.symm ▸ h)⟩
  | var =>
    cases x <;> cases e
    cases y <;> cases g
    obtain ⟨_,s⟩ := slack _ _
    exact ⟨_,.var _ s⟩
  | abs _ i =>
    cases x <;> cases e
    cases y <;> cases g
    obtain ⟨rfl,ax⟩ := a
    obtain ⟨rfl,by'⟩ := b
    obtain ⟨d,k⟩ := i ax by' rfl rfl
    obtain ⟨m,l⟩ := slack _ _
    exact ⟨max m d,.abs ⟨l.widen (by omega),(skewStable _).fixed true⟩
      (k.widen (Nat.le_max_right ..) ax.static)⟩
  | app _ _ i j =>
    cases x <;> cases e
    cases y <;> cases g
    obtain ⟨d,k⟩ := i a.1 b.1 rfl rfl
    obtain ⟨m,l⟩ := j a.2 b.2 rfl rfl
    obtain ⟨c,w⟩ := slack _ _
    exact ⟨c+m+d,.app (w.widen (by omega)) (k.widen (by omega) a.1.static)
      (l.widen (by omega) a.2.static)⟩

end RangeH.Marks.Clock
