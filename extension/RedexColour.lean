import extension.ClockDescent

/- Each redex present at the start receives one of two colours.
   Its residuals keep that colour, including when copied. No colour
   is given to a redex formed later. -/
namespace RangeH.Marks.Clock
open L
namespace Colour

inductive Tree (α : Type) where
  | var (i : Nat)
  | abs (b : Tree α)
  | app (f a : Tree α)
  | old (key : α) (b a : Tree α)

open RangeH.Marks.Clock.Colour.Tree

abbrev Term := Tree Bool
variable {α : Type}

def Tree.raw : Tree α → Tm
  | var i => .v i
  | abs b => .lam b.raw
  | app f a => .ap f.raw a.raw
  | old _ b a => .ap (.lam b.raw) a.raw

def Fresh : Tree α → Prop
  | abs _ => False
  | _ => True

/-- Each initially present redex is represented by `old`. -/
def Initial : Tree α → Prop
  | var _ => True
  | abs b => Initial b
  | app f a => Fresh f ∧ Initial f ∧ Initial a
  | old _ b a => Initial b ∧ Initial a

def rename (s : Nat → Nat) : Tree α → Tree α
  | var i => var (s i)
  | abs b => abs (rename (inc s) b)
  | app f a => app (rename s f) (rename s a)
  | old c b a => old c (rename (inc s) b) (rename s a)

def shift (s : Nat → Tree α) : Nat → Tree α
  | 0 => var 0
  | i+1 => rename Nat.succ (s i)

def subst (s : Nat → Tree α) : Tree α → Tree α
  | var i => s i
  | abs b => abs (subst (shift s) b)
  | app f a => app (subst s f) (subst s a)
  | old c b a => old c (subst (shift s) b) (subst s a)

def insert (b a : Tree α) := subst (fun i => Nat.casesOn i a var) b

/-- Parallel reduction which may use any new redex, but may
    contract an old redex only if it has the required property. -/
inductive Step (ok : α → Prop) : Tree α → Tree α → Prop where
  | var (i) : Step ok (var i) (var i)
  | abs {b d} : Step ok b d → Step ok (abs b) (abs d)
  | app {f g a u} : Step ok f g → Step ok a u → Step ok (app f a) (app g u)
  | keep {k b d a u} : Step ok b d → Step ok a u → Step ok (old k b a) (old k d u)
  | fire {k b d a u} : ok k → Step ok b d → Step ok a u → Step ok (old k b a) (insert d u)
  | new {b d a u} : Step ok b d → Step ok a u → Step ok (app (abs b) a) (insert d u)

inductive Steps (ok : α → Prop) : Tree α → Tree α → Prop where
  | refl (t) : Steps ok t t
  | step {t u v} : Step ok t u → Steps ok u v → Steps ok t v

def unit : Bool → Rank
  | true => ⟨1,0⟩
  | false => ⟨0,1⟩

def write : Term → L
  | var i => v zero i
  | abs b => lam zero none (write b)
  | app f a => ap zero (write f) (write a)
  | old c b a => ap zero (lam (unit c) none (write b)) (write a)

@[simp] theorem rawWrite (t) : (write t).raw = t.raw := by
  induction t <;> simp_all [write,Tree.raw,L.raw]

def Pure (c : Bool) (p : Rank) := if c then p.r = 0 else p.l = 0

def Hot (x : L) := ∀ ⦃p m b⦄, x = lam p m b → 0 < height p

/-- The only places which may record the opposite colour are
    the operator lambdas of residuals of original redexes. -/
inductive Tracks (c : Bool) : Term → L → Prop where
  | var {p} (i) : Pure c p → Tracks c (var i) (v p i)
  | abs {b p x} : Pure c p → Tracks c b x → Tracks c (abs b) (lam p none x)
  | app {f a p x y} : Pure c p → Hot x → Tracks c f x → Tracks c a y →
      Tracks c (app f a) (ap p x y)
  | old {k b a p x y} : Pure c p → Tracks c b x → Tracks c a y →
      Tracks c (old k b a) (ap p (lam (unit k) none x) y)

variable {c k : Bool} {p q : Rank} {b d f a u t : Term} {x y z : L}

theorem Pure.zero (c) : Pure c zero := by cases c <;> rfl

theorem Pure.unit (c) : Pure c (Colour.unit c) := by cases c <;> rfl

theorem Pure.join (e : Pure c p) (h : Pure c q) : Pure c (Clock.join p q) := by
  cases c <;> simp_all [Pure, Clock.join]

theorem Pure.tick (e : Pure c p) (k : 0 < height p) : Pure c (Clock.tick none p) := by
  cases c <;> simp [Pure,Clock.tick,height] at * <;> split <;> simp_all <;> omega

theorem Tracks.start (c) (h : Initial t) : Tracks c t (write t) := by
  induction t with
  | var => exact .var _ (.zero c)
  | abs _ i => exact .abs (.zero c) (i h)
  | old _ _ _ i j => exact .old (.zero c) (i h.1) (j h.2)
  | app f _ i j =>
    refine .app (.zero c) ?_ (i h.2.1) (j h.2.2)
    intro _ _ _ e
    cases f <;> simp_all [write,Initial,Fresh]

theorem Tracks.raw (h : Tracks c t x) : x.raw = t.raw := by
  induction h <;> simp_all only [L.raw,Tree.raw]

theorem Tracks.raise (h : Tracks c t x) (w : Pure c p) : Tracks c t (rise p x) := by
  cases h with
  | var _ a => exact .var _ (w.join a)
  | abs a b => exact .abs (w.join a) b
  | app a m b d => exact .app (w.join a) m b d
  | old a b d => exact .old (w.join a) b d

theorem Hot.raise (h : Hot x) (p) : Hot (rise p x) := by
  intro r m b e
  cases x with
  | v | ap => cases e
  | lam =>
    simp only [rise] at e
    cases e
    have z := h rfl
    simp only [height,join] at *; omega

theorem hotRight (k : 0 < height p) (x) : Hot (rise p x) := by
  intro _ _ _ e
  cases x with
  | v | ap => cases e
  | lam => simp only [rise] at e; cases e; simp only [height,join] at *; omega

theorem Hot.lift (h : Hot x) (s) : Hot (liftL s x) := by
  intro _ _ _ e
  cases x with
  | v | ap => cases e
  | lam => cases e; exact h rfl

theorem Tracks.lift (h : Tracks c t x) (s) : Tracks c (rename s t) (liftL s x) := by
  induction h generalizing s with
  | var _ k => exact .var _ k
  | abs p _ i => exact .abs p (i _)
  | app p l _ _ i j => exact .app p (l.lift _) (i _) (j _)
  | old p _ _ i j => exact .old p (i _) (j _)

private def Agree (c : Bool) (s : Nat → Term) (r : MapL) :=
  ∀ i, Tracks c (s i) (r i) ∧ Hot (r i)

variable {s : Nat → Term} {r : MapL}

private theorem Agree.shifted (h : Agree c s r) : Agree c (shift s) (shiftL r) := by
  intro i
  cases i with
  | zero => exact ⟨.var _ (.zero c),fun _ _ _ e => by cases e⟩
  | succ i => exact ⟨(h i).1.lift _,(h i).2.lift _⟩

private theorem Hot.fill (h : Hot x) (g : Agree c s r) : Hot (fill r x) := by
  cases x with
  | v p i => exact (g i).2.raise _
  | lam => intro _ _ _ e; cases e; exact h rfl
  | ap => intro _ _ _ e; cases e

private theorem Tracks.fill (h : Tracks c t x) (g : Agree c s r) :
    Tracks c (subst s t) (Clock.fill r x) := by
  induction h generalizing s r with
  | var i p => exact (g i).1.raise p
  | abs p _ i => exact .abs p (i g.shifted)
  | app p l _ _ i j => exact .app p (l.fill g) (i g) (j g)
  | old p _ _ i j => exact .old p (i g.shifted) (j g)

theorem Tracks.fire (h : Tracks c b x) (g : Tracks c a y)
    (w : Pure c p) (e : Pure c q) (k : 0 < height q) :
    Tracks c (insert b a) (Clock.fire p q none x y) ∧ Hot (Clock.fire p q none x y) := by
  have m := e.tick k
  have l : 0 < height (tick none q) := by rw [tickHigh]; omega
  constructor
  · apply Tracks.raise _ (w.join m)
    apply Tracks.fill h
    intro i
    cases i with
    | zero => exact ⟨g.raise m,hotRight l _⟩
    | succ => exact ⟨.var _ (.zero c), fun _ _ _ e => by cases e⟩
  apply hotRight
  simp only [height,join] at *
  omega

theorem Step.track (h : Step (· = c) t u) (a : Tracks c t x) :
    ∃ n y, P n x y ∧ Tracks c u y ∧ (Hot x → Hot y) := by
  induction h generalizing x with
  | var =>
    cases a
    exact ⟨0,_,.var _ _,.var _ (by assumption),id⟩
  | abs _ i =>
    cases a with | abs p a =>
    obtain ⟨n,y,g,t,_⟩ := i a
    exact ⟨n,_,.abs g,.abs p t,fun h _ _ _ e => by cases e; exact h rfl⟩
  | app _ _ i j =>
    cases a with | app p m b d =>
    obtain ⟨n,_,g,t,w⟩ := i b
    obtain ⟨k,_,f,u,_⟩ := j d
    exact ⟨max n k,_,.app (g.mono (Nat.le_max_left ..)) (f.mono (Nat.le_max_right ..)),
      .app p (w m) t u,fun _ _ _ _ e => by cases e⟩
  | keep _ _ i j =>
    cases a with | old p b d =>
    obtain ⟨n,_,g,t,_⟩ := i b
    obtain ⟨k,_,f,u,_⟩ := j d
    exact ⟨max n k,_,.app (.abs (g.mono (Nat.le_max_left ..))) (f.mono (Nat.le_max_right ..)),
      .old p t u,fun _ _ _ _ e => by cases e⟩
  | fire h _ _ i j =>
    cases h
    cases a with | old p b d =>
    obtain ⟨n,_,g,t,_⟩ := i b
    obtain ⟨k,_,f,u,_⟩ := j d
    have v := t.fire u p (Pure.unit c) (by cases c <;> decide)
    exact ⟨height (unit c)+n+k+1,_,.beta (by omega) (g.mono (by omega)) (f.mono (by omega)),
      v.1,fun _ => v.2⟩
  | new _ _ i j =>
    cases a with | app p m b d =>
    cases b with | @abs b r z q h =>
    obtain ⟨n,_,g,t,_⟩ := i h
    obtain ⟨k,_,f,u,_⟩ := j d
    have v := t.fire u p q (m rfl)
    exact ⟨height r+n+k+1,_,.beta (by omega) (g.mono (by omega)) (f.mono (by omega)),
      v.1,fun _ => v.2⟩

theorem Steps.track (h : Steps (· = c) t u) (a : Tracks c t x) :
    ∃ n y, Flow n x y ∧ Tracks c u y := by
  induction h generalizing x with
  | refl => exact ⟨0,_,.refl _,a⟩
  | step p _ i =>
    obtain ⟨n,_,g,t,_⟩ := p.track a
    obtain ⟨k,_,f,u⟩ := i t
    exact ⟨max n k,_,.step (g.mono (Nat.le_max_left ..)) (f.mono (Nat.le_max_right ..)),u⟩

/-- At the start, colours must agree. At the return, a surviving
    red redex may not face a surviving blue one. A freshly created
    redex can face either colour. -/
inductive Match (start : Bool) (edge : α → α → Prop) : Tree α → Tree α → Prop where
  | erase {t u : Tree α} : (¬ Sol t.raw) → Match start edge t u
  | var (i) : Match start edge (var i) (var i)
  | abs {b d : Tree α} : Match start edge b d → Match start edge (abs b) (abs d)
  | app {f g a u : Tree α} : Match start edge f g → Match start edge a u →
      Match start edge (app f a) (app g u)
  | old {k l : α} {b d a u : Tree α} : edge k l →
      Match start edge b d → Match start edge a u → Match start edge (old k b a) (old l d u)
  | left {k : α} {b d a u : Tree α} : start = false → Match start edge b d → Match start edge a u →
      Match start edge (old k b a) (app (abs d) u)
  | right {k : α} {b d a u : Tree α} : start = false → Match start edge b d → Match start edge a u →
      Match start edge (app (abs b) a) (old k d u)

abbrev Related (start : Bool) := Match start (fun k l : Bool =>
  if start then k = l else k = true → l = true)

theorem Related.initial (h : Related true t u) : Link Eq (write t) (write u) := by
  induction h with
  | erase e => exact .erase (by simpa only [rawWrite])
  | var => exact .var _ rfl
  | abs _ i => exact .abs ⟨rfl,autoEq⟩ i
  | app _ _ i j => exact .app rfl i j
  | old h _ _ i j =>
    simp only [if_true] at h
    subst_vars
    exact .app rfl (.abs ⟨rfl,autoEq⟩ i) j
  | left e | right e => cases e

private theorem side (p' : Pure false p) (q' : Pure true q) : Skew 0 p q := by
  simp [Pure, Skew] at *
  omega

private theorem unmarkedL (p' : Pure false p) (k : 0 < height p) (l : Bool) :
    Skew 0 p (unit l) := by
  cases l <;> simp [Pure,height,Skew,unit] at * <;> omega

private theorem unmarkedR (q' : Pure true q) (k : 0 < height q) (l : Bool) :
    Skew 0 (unit l) q := by
  cases l <;> simp [Pure,height,Skew,unit] at * <;> omega

private theorem bothMarked {l : Bool} (w : k = true → l = true) :
    Skew 0 (unit k) (unit l) := by
  cases k <;> cases l <;> simp_all [Skew,unit]

theorem Related.final (h : Related false t u) (a : Tracks false t x) (b : Tracks true u y) :
    Link (Skew 0) x y := by
  induction h generalizing x y with
  | erase e => exact .erase (by rw [a.raw]; exact e)
  | var =>
    cases a with | var _ p =>
    cases b with | var _ q =>
    exact .var _ (side p q)
  | abs _ i =>
    cases a with | abs p a =>
    cases b with | abs q b =>
    exact .abs ⟨side p q,autoSkew⟩ (i a b)
  | app _ _ i j =>
    cases a with | app p _ f t =>
    cases b with | app q _ g u =>
    exact .app (side p q) (i f g) (j t u)
  | old e _ _ i j =>
    cases a with | old p f t =>
    cases b with | old q g u =>
    exact .app (side p q) (.abs ⟨bothMarked e,autoSkew⟩ (i f g)) (j t u)
  | left _ _ _ i j =>
    cases a with | old p f t =>
    cases b with | app q m g u =>
    cases g with | abs w h =>
    exact .app (side p q) (.abs ⟨unmarkedR w (m rfl) _,autoSkew⟩ (i f h)) (j t u)
  | right _ _ _ i j =>
    cases a with | app p m f t =>
    cases b with | old q g u =>
    cases f with | abs w h =>
    exact .app (side p q) (.abs ⟨unmarkedL w (m rfl) _,autoSkew⟩ (i h g)) (j t u)

/-- A sufficient condition on the residuals in one concrete return.
    There is no bound on the number of created redexes or on copies. -/
theorem compatibleColour (ht : Initial t) (hu : Initial u) (h : Related true t u)
    (l : Steps (· = true) t a) (r : Steps (· = false) u b) (e : Related false b a) :
    Sync t.raw u.raw ∧ Sync b.raw a.raw := by
  obtain ⟨m,x,f,v⟩ := l.track (Tracks.start _ ht)
  obtain ⟨n,y,g,w⟩ := r.track (Tracks.start _ hu)
  have ret : Return (max m n) 0 (write t) (write u) :=
    ⟨h.initial,x,y,f.mono (Nat.le_max_left ..),g.mono (Nat.le_max_right ..),e.final w v⟩
  refine ⟨by simpa only [rawWrite] using compatible ret,?_⟩
  rw [← w.raw,← v.raw]
  exact compatibleEnd h.initial (f.mono (Nat.le_max_left m n)) (g.mono (Nat.le_max_right m n))
    (e.final w v)

end Colour
end RangeH.Marks.Clock
