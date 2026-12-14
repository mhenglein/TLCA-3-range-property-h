import extension.Captured
import extension.RedexColour

/- On one reduction only, ask that a chosen set of operator lambdas
   be preserved exactly on survivors, with no new members. The other
   reduction can be arbitrary. -/
namespace RangeH.Marks.Clock
open L Colour Frontier

/-- A test of a redex, applied to its body and operand. It must
    persist under internal reduction and external substitution. -/
structure RedexTest where
  test : Tm → Tm → Bool
  step : ∀ {t u a b}, Par t u → Par a b → test t a = true → test u b = true
  subst : ∀ {t a} s, test t a = true → test (sub (up s) t) (sub s a) = true

namespace RedexTest
variable {G : RedexTest} {c w k : Bool} {t u f a b : Tm} {x y z : L}
  {p q : Rank} {m n : Nat}

def selects (G : RedexTest) : Tm → Tm → Bool
  | .lam t, a => G.test t a
  | _, _ => false

theorem selectsStep (G : RedexTest) (h : Par t u) (l : Par a b)
    (e : G.selects t a = true) : G.selects u b = true := by
  cases h with
  | lam h => exact G.step h l e
  | var | ap | beta => cases e

theorem selectsSub (G : RedexTest) (s) (e : G.selects t a = true) :
    G.selects (sub s t) (sub s a) = true := by
  cases t with
  | lam => exact G.subst s e
  | v | ap => cases e

/-- Selection propagates in the same direction across both comparisons.
    False means upwards and true means downwards. -/
def Order (c l r : Bool) := if c then (r = true → l = true) else (l = true → r = true)

def Preserved (G : RedexTest) (c : Bool) :=
  ∀ ⦃t u a b⦄, Approx t u → Approx a b → Sol (.ap (.lam t) a) →
    Order c (G.test t a) (G.test u b)

def Even (G : RedexTest) :=
  ∀ ⦃t u a b⦄, Approx t u → Approx a b → Sol (.ap (.lam t) a) → G.test t a = G.test u b

theorem Order.refl (c p : Bool) : Order c p p := by cases c <;> exact id

theorem Even.preserved (e : G.Even) (c) : G.Preserved c := by
  intro t u a b l r s
  rw [e l r s]
  exact .refl _ _

theorem Preserved.app (e : G.Preserved c) (h : Approx t u) (l : Approx a b) (s : Sol (.ap t a)) :
    Order c (G.selects t a) (G.selects u b) := by
  cases h with
  | abs h => exact e h l s
  | var | app => exact .refl _ _
  | erase d => exact (d s.left).elim

/-- The flag records selection by the parent application. -/
def cost (c free : Bool) := if free then zero else unit c

def ink (G : RedexTest) (c w : Bool) : Tm → L
  | .v i => v (unit c) i
  | .ap f a => ap (unit c) (ink G c (G.selects f a) f) (ink G c false a)
  | .lam b => lam (cost c w) c (ink G c false b)

@[simp] theorem rawInk (G : RedexTest) (c w t) : (G.ink c w t).raw = t := by
  induction t generalizing w <;> simp_all only [ink,L.raw]

private def Paid (c k free : Bool) (p : Rank) :=
  if k then p = cost c free else Colour.Pure c p ∧ (free = false → 0 < height p)

private def Bound (G : RedexTest) (c k w : Bool) : L → Prop
  | v p _ => Paid c k false p
  | ap p f a => Paid c k false p ∧ Bound G c k (G.selects f.raw a.raw) f ∧ Bound G c k false a
  | lam p d b => d = c ∧ Paid c k w p ∧ Bound G c k false b

private theorem exactInk (G : RedexTest) (c w t) : Bound G c true w (G.ink c w t) := by
  induction t generalizing w <;> simp_all only [Bound,ink,Paid,cost,rawInk] <;> simp

private theorem Paid.weaken {e : Bool} (h : Paid c true e p) : Paid c false e p := by
  simp only [Paid,if_true] at h
  subst p
  cases c <;> cases e <;> simp [Paid,cost,Colour.Pure,zero,unit,height]

private theorem Bound.weaken (h : Bound G c true w x) : Bound G c false w x := by
  induction x generalizing w with
  | v => exact Paid.weaken h
  | lam _ _ _ i => exact ⟨h.1,h.2.1.weaken,i h.2.2⟩
  | ap _ _ _ i j => exact ⟨h.1.weaken,i h.2.1,j h.2.2⟩

private theorem Paid.stay {e d : Bool} (h : Paid c false e p) (a : e = true → d = true) :
    Paid c false d p :=
  ⟨h.1,fun f => h.2 (by cases e <;> simp_all)⟩

private theorem Paid.raise {e : Bool} (h : Paid c false e p) (a : Colour.Pure c q) :
    Paid c false e (join q p) := by
  refine ⟨a.join h.1,fun z => ?_⟩
  have g := h.2 z
  simp only [height,join] at *
  omega

private theorem Bound.raise (h : Bound G c false w x) (a : Colour.Pure c p) :
    Bound G c false w (rise p x) := by
  cases x with
  | v => exact Paid.raise h a
  | lam => exact ⟨h.1,h.2.1.raise a,h.2.2⟩
  | ap => exact ⟨h.1.raise a,h.2⟩

private theorem Bound.any (h : Bound G c false false x) : Bound G c false w x := by
  cases x with
  | v | ap => exact h
  | lam => exact ⟨h.1,h.2.1.stay (by simp),h.2.2⟩

private theorem Bound.lift {d} (h : Bound G c false w x) (s) (e : w = true → d = true) :
    Bound G c false d (liftL s x) := by
  induction x generalizing w d s with
  | v => exact h
  | lam _ _ _ i => exact ⟨h.1,h.2.1.stay e,i h.2.2 _ id⟩
  | ap _ _ _ i j =>
    refine ⟨h.1,i h.2.1 _ ?_,j h.2.2 _ id⟩
    rw [rawLift,rawLift]
    intro k
    rw [← sub_id (ren _ _),sub_ren,← sub_id (ren _ _),sub_ren]
    exact G.selectsSub _ k

private def Given (G : RedexTest) (c : Bool) (s : MapL) :=
  ∀ i, Bound G c false false (s i) ∨ ∃ j, s i = fresh j

private theorem Bound.fill {d} (h : Bound G c false w x) {s} (a : Given G c s) (e : w = true → d = true) :
    Bound G c false d (Clock.fill s x) := by
  induction x generalizing w d s with
  | v p i =>
    change Bound _ _ _ _ (rise p (s i))
    change Paid c false false p at h
    rcases a i with l|⟨_,l⟩
    · exact (l.raise h.1).any
    rw [l]
    change Paid c false false (join p zero)
    rwa [joinComm,joinZero]
  | ap _ _ _ i j =>
    refine ⟨h.1,i h.2.1 a ?_,j h.2.2 a id⟩
    rw [rawFill,rawFill]
    exact G.selectsSub _
  | lam _ _ _ i =>
    refine ⟨h.1,h.2.1.stay e,i h.2.2 ?_ id⟩
    intro j
    cases j with
    | zero => exact .inr ⟨0,rfl⟩
    | succ j =>
      rcases a j with l|⟨k,l⟩
      · exact .inl (l.lift _ id)
      exact .inr ⟨k+1,by simp only [shiftL,consL,l]; rfl⟩

private theorem Bound.step {v} (h : Bound G c false w x) (l : P n x y)
    (k : w = true → v = true) : Bound G c false v y := by
  induction l generalizing w v with
  | var => exact h
  | app p q i j => exact ⟨h.1,i h.2.1 (G.selectsStep p.raw q.raw),j h.2.2 id⟩
  | abs _ i => exact ⟨h.1,h.2.1.stay k,i h.2.2 id⟩
  | @beta p r d b f t a _ _ _ i j =>
    have e : d = some c := h.2.1.1
    subst d
    have g : Colour.Pure c (tick c r) := by
      have z : Colour.Pure c r := h.2.1.2.1.1
      cases c <;> exact z
    apply Bound.raise _ ((show Colour.Pure c p from h.1.1).join g)
    apply Bound.any
    refine (i h.2.1.2.2 id).fill ?_ id
    intro k
    cases k with
    | zero => exact .inl ((j h.2.2 id).raise g)
    | succ => exact .inr ⟨_,rfl⟩

private theorem Bound.flow (h : Bound G c false w x) (l : Flow n x y) :
    Bound G c false w y := by
  induction l with
  | refl => exact h
  | step p _ i => exact i (h.step p id)

private theorem Bound.exact (h : Bound G c true w x) : G.ink c w x.raw = x := by
  induction x generalizing w with
  | v _ i => exact congrArg (fun p => v p i) (Eq.symm h)
  | ap _ _ _ i j =>
    obtain ⟨rfl,f,a⟩ := h
    rw [L.raw,ink,i f,j a]
    rfl
  | lam _ _ _ i =>
    obtain ⟨rfl,rfl,b⟩ := h
    rw [L.raw,ink,i b]

private theorem choose {e d} (h : Order c e d) :
    ∃ p, Paid c (!c) e p ∧ Paid c c d p := by
  cases c with
  | false =>
    refine ⟨cost false e,rfl,?_⟩
    exact (Paid.weaken (e := e) rfl).stay h
  | true =>
    refine ⟨cost true d,?_,rfl⟩
    exact (Paid.weaken (e := d) rfl).stay h

private theorem start {d} (h : Approx t u) (g : G.Preserved c) (p : Order c w d) :
    ∃ x y, x.raw = t ∧ y.raw = u ∧ Link Eq x y ∧
      Bound G c (!c) w x ∧ Bound G c c d y := by
  have dead {t u w d} (h : ¬ Sol t) :
      ∃ x y, x.raw = t ∧ y.raw = u ∧ Link Eq x y ∧
        Bound G c (!c) w x ∧ Bound G c c d y := by
    refine ⟨_,_,rawInk G c w t,rawInk G c d u,.erase (by simpa only [rawInk]),?_⟩
    cases c with
    | false => exact ⟨exactInk ..,(exactInk ..).weaken⟩
    | true => exact ⟨(exactInk ..).weaken,exactInk ..⟩
  induction h generalizing w d with
  | erase e => exact dead e
  | var i =>
    obtain ⟨r,j,k⟩ := choose (Order.refl c false)
    exact ⟨.v r i,.v r i,rfl,rfl,.var _ rfl,j,k⟩
  | abs _ i =>
    obtain ⟨r,j,k⟩ := choose p
    obtain ⟨x,y,rfl,rfl,l,a,b⟩ := i (Order.refl _ false)
    exact ⟨.lam r c x,.lam r c y,rfl,rfl,.abs ⟨rfl,stableEq.fixed c⟩ l,
      ⟨rfl,j,a⟩,rfl,k,b⟩
  | @app f u a b l r i j =>
    by_cases s : Sol (.ap f a)
    · obtain ⟨p,q,k⟩ := choose (Order.refl c false)
      obtain ⟨x,y,rfl,rfl,h,m,n⟩ := i (g.app l r s)
      obtain ⟨a,b,rfl,rfl,e,v,w⟩ := j (Order.refl _ false)
      exact ⟨.ap p x a,.ap p y b,rfl,rfl,.app rfl h e,⟨q,m,v⟩,k,n,w⟩
    exact dead s

private theorem paidSkew {e d} (h : Order c e d) (l : Paid c c e p) (r : Paid c (!c) d q) :
    Skew 0 p q := by
  cases c <;> cases e <;> cases d <;>
    simp_all [Order,Paid,cost,unit,zero,Skew,Colour.Pure,height] <;> omega

private theorem finish {d} (h : Approx x.raw y.raw) (g : G.Preserved c) (e₀ : Order c w d)
    (a : Bound G c c w x) (b : Bound G c (!c) d y) : Link (Skew 0) x y := by
  generalize e : x.raw = t at h
  generalize z : y.raw = u at h
  induction h generalizing w d x y with
  | erase no => exact .erase (e.symm ▸ no)
  | var =>
    cases x <;> cases e
    cases y <;> cases z
    exact .var _ (paidSkew (.refl _ _) a b)
  | app l r i j =>
    cases x <;> cases e
    cases y <;> cases z
    have split {a b f g : Tm} (_ : Approx f g) (_ : Approx a b) := Classical.em (Sol (.ap f a))
    rcases split l r with k|k
    · exact .app (paidSkew (.refl _ _) a.1 b.1)
        (i (g.app l r k) a.2.1 b.2.1 rfl rfl) (j (.refl _ _) a.2.2 b.2.2 rfl rfl)
    exact .erase k
  | abs _ i =>
    cases x <;> cases e
    cases y <;> cases z
    obtain ⟨rfl,p,s⟩ := a
    obtain ⟨rfl,q,d⟩ := b
    exact .abs ⟨paidSkew e₀ p q,(skewStable _).fixed _⟩ (i (.refl _ _) s d rfl rfl)

/-- For each coordinate choice there is a labelled reduction to the
    freshly marked endpoint. Its rank bound may depend on the choice. -/
def Exact (G : RedexTest) (w : Bool) (t u : Tm) :=
  ∀ c, ∃ n, Flow n (G.ink c w t) (G.ink c w u)

theorem Exact.red (h : G.Exact w t u) : Red t u := by
  obtain ⟨_,d⟩ := h true
  simpa only [rawInk] using d.raw

theorem Exact.refl (G : RedexTest) (w t) : G.Exact w t t :=
  fun _ => ⟨0,.refl _⟩

private theorem chain (p : Flow n x y) (q : Flow n y z) : Flow n x z := by
  induction p with
  | refl => exact q
  | step l _ i => exact .step l (i q)

abbrev Moves (x y : L) := ∃ n, Flow n x y

theorem movesTrans (p : Moves x y) (q : Moves y z) : Moves x z := by
  obtain ⟨_,h⟩ := p
  obtain ⟨_,g⟩ := q
  exact ⟨_,chain (h.mono (Nat.le_max_left ..)) (g.mono (Nat.le_max_right ..))⟩

theorem movesApp {l} (p : Moves x y) (q : Moves z l) (r) :
    Moves (ap r x z) (ap r y l) := by
  have left {n x y} (h : Flow n x y) (p z) : Flow n (ap p x z) (ap p y z) := by
    induction h with
    | refl => exact .refl _
    | step s _ i => exact .step (.app s (.refl _ _)) i
  have right {n x y} (h : Flow n x y) (p z) : Flow n (ap p z x) (ap p z y) := by
    induction h with
    | refl => exact .refl _
    | step s _ i => exact .step (.app (.refl _ _) s) i
  obtain ⟨_,h⟩ := p
  obtain ⟨_,g⟩ := q
  exact ⟨_,chain (left (h.mono (Nat.le_max_left ..)) _ _) (right (g.mono (Nat.le_max_right ..)) _ _)⟩

theorem movesAbs (p : Moves x y) (r c) : Moves (lam r c x) (lam r c y) := by
  have body {n x y} (k : Flow n x y) (c r) : Flow n (lam r c x) (lam r c y) := by
    induction k with
    | refl => exact .refl _
    | step s _ i => exact .step (.abs s) i
  obtain ⟨_,k⟩ := p
  exact ⟨_,body k _ _⟩

theorem Exact.trans (p : G.Exact w t u) (q : G.Exact w u f) : G.Exact w t f :=
  fun c => movesTrans (p c) (q c)

theorem Exact.app (p : G.Exact (G.selects t a) t u) (q : G.Exact false a b)
    (e : G.selects t a = G.selects u b) :
    G.Exact w (.ap t a) (.ap u b) := by
  intro c
  rw [ink,ink,← e]
  exact movesApp (p c) (q c) _

theorem Exact.abs (p : G.Exact false t u) : G.Exact w (.lam t) (.lam u) :=
  fun c => movesAbs (p c) _ _

private theorem agreement (l : Link Eq x y) (p : Flow n x z) {r}
    (q : Flow m y r) (e : Link (Skew 0) r z) :
    Sync x.raw y.raw ∧ Sync r.raw z.raw := by
  have i := p.mono (Nat.le_max_left n m)
  have j := q.mono (Nat.le_max_right n m)
  exact ⟨compatible ⟨l,_,_,i,j,e⟩,compatibleEnd l i j e⟩

theorem agreeUp (g : G.Preserved false) (l : Approx t u) (h : G.Exact false t a)
    (q : Red u b) (k : Approx b a) : Sync t u ∧ Sync b a := by
  obtain ⟨x,y,rfl,rfl,e,v,w⟩ := start l g (.refl _ false)
  obtain ⟨_,i⟩ := h false
  rw [v.exact] at i
  obtain ⟨_,_,j,rfl⟩ := Flow.label q y rfl
  have f := finish (by simpa only [rawInk] using k) g (.refl _ false)
    (w.flow j) (exactInk G false false a)
  simpa only [rawInk] using agreement e i j f

theorem agreeDown (g : G.Preserved true) (l : Approx t u) (p : Red t a)
    (h : G.Exact false u b) (k : Approx b a) : Sync t u ∧ Sync b a := by
  obtain ⟨x,y,rfl,rfl,e,v,w⟩ := start l g (.refl _ false)
  obtain ⟨_,i⟩ := h true
  rw [w.exact] at i
  obtain ⟨_,_,j,rfl⟩ := Flow.label p x rfl
  have f := finish (by simpa only [rawInk] using k) g (.refl _ false)
    (exactInk G true false b) (v.flow j)
  simpa only [rawInk] using agreement e j i f

/-- It suffices for either one of the two reductions to produce
    the prescribed marks. The other one has no restrictions. -/
theorem agree (g : G.Even) (l : Approx t u) (p : Red t a) (q : Red u b) (k : Approx b a)
    (h : G.Exact false t a ∨ G.Exact false u b) : Sync t u ∧ Sync b a :=
  h.elim (fun e => agreeUp (g.preserved _) l e q k)
    (fun e => agreeDown (g.preserved _) l p e k)

end RedexTest

end RangeH.Marks.Clock
