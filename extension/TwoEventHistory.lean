import extension.FixedOperator

/- Histories for the two-event problem. The bookkeeping for commuting
   substitution with labelled contraction follows Rank.lean. Use
   noncommutative words in place of the maximum, distinguishing
   the path through the result from the path through the argument.
   A numerical projection retains the original termination theorem. -/
namespace RangeH.Marks.Clock.TwoEvent.History

abbrev Word := List Nat

structure Label where
  log : Word
  level : Nat
  bounded : level ≤ log.length

def base (w : Word) : Label := ⟨w,0,Nat.zero_le _⟩
def unit : Label := base []

def cat (p q : Label) : Label :=
  ⟨p.log ++ q.log,max p.level q.level,by
    rw [List.length_append]
    have := p.bounded
    have := q.bounded
    omega⟩

def tick (operand : Bool) (p : Label) : Label :=
  ⟨(if operand then 2 else 0)::(p.log ++ [if operand then 3 else 1]),p.level+1,
    by simp; have := p.bounded; omega⟩

private theorem labelEq {p q : Label} (e : p.log = q.log) (l : p.level = q.level) :
    p = q := by
  cases p; cases q; congr

private theorem catAssoc (a b c) : cat (cat a b) c = cat a (cat b c) :=
  labelEq (List.append_assoc ..) (Nat.max_assoc ..)

@[simp] private theorem catUnit (a) : cat unit a = a :=
  labelEq rfl (Nat.zero_max _)

inductive L where
  | v (p : Label) (i : Nat)
  | ap (p : Label) (f a : L)
  | lam (p : Label) (b : L)

open RangeH.Marks.Clock.TwoEvent.History.L

def rise (p : Label) : L → L
  | v q i => v (cat p q) i
  | ap q f a => ap (cat p q) f a
  | lam q b => lam (cat p q) b

@[simp] private theorem riseZero (t) : rise unit t = t := by cases t <;> simp [rise]
private theorem riseRise (p q t) : rise p (rise q t) = rise (cat p q) t := by
  cases t <;> simp [rise,catAssoc]

abbrev MapL := Nat → L
abbrev fresh : MapL := v unit

def liftL (r : Nat → Nat) : L → L
  | v p i => v p (r i)
  | ap p f a => ap p (liftL r f) (liftL r a)
  | lam p b => lam p (liftL (inc r) b)

def consL (a : L) (s : MapL) : MapL
  | 0 => a
  | i+1 => s i

def shiftL (s : MapL) : MapL := consL (fresh 0) (fun i => liftL Nat.succ (s i))

def fill (s : MapL) : L → L
  | v p i => rise p (s i)
  | ap p f a => ap p (fill s f) (fill s a)
  | lam p b => lam p (fill (shiftL s) b)

def plug (b x : L) := fill (consL x fresh) b

def fire (p r : Label) (b x : L) :=
  rise (cat p (tick false r)) (plug b (rise (tick true r) x))

private theorem liftRise (s p t) : liftL s (rise p t) = rise p (liftL s t) := by cases t <;> rfl

private theorem fillRise (s p t) : fill s (rise p t) = rise p (fill s t) := by
  cases t with
  | v => exact (riseRise _ _ _).symm
  | ap | lam => rfl

@[simp] private theorem liftId (t) : liftL id t = t := by
  have h : inc id = id := funext fun i => by cases i <;> rfl
  induction t <;> simp_all [liftL]

@[simp] private theorem fillId (t) : fill fresh t = t := by
  have h : shiftL fresh = fresh := funext fun i => by cases i <;> rfl
  induction t with
  | v p i => change v (cat p unit) i = v p i; rw [show cat p unit = p from labelEq (List.append_nil _) (Nat.max_zero _)]
  | ap _ _ _ ih ik => simp [fill,ih,ik]
  | lam _ _ ih => simp [fill,h,ih]

private theorem liftLift (t r s) :
    liftL r (liftL s t) = liftL (fun i => r (s i)) t := by
  induction t generalizing r s with
  | v => rfl
  | ap _ _ _ a b => simp only [liftL,a,b]
  | lam _ _ a =>
    have h : (fun i => inc r (inc s i)) = inc (fun i => r (s i)) :=
      funext fun i => by cases i <;> rfl
    simp only [liftL,a,h]

private theorem fillLift (t s r) :
    fill s (liftL r t) = fill (fun i => s (r i)) t := by
  induction t generalizing s r with
  | v => rfl
  | ap _ _ _ a b => simp only [liftL,fill,a,b]
  | lam _ _ a =>
    have h : (fun i => shiftL s (inc r i)) = shiftL (fun i => s (r i)) :=
      funext fun i => by cases i <;> rfl
    simp only [liftL,fill,a,h]

private theorem liftFill (t r s) :
    liftL r (fill s t) = fill (fun i => liftL r (s i)) t := by
  induction t generalizing r s with
  | v => exact liftRise _ _ _
  | ap _ _ _ a b => simp only [liftL,fill,a,b]
  | lam _ _ a =>
    have h : (fun i => liftL (inc r) (shiftL s i)) = shiftL (fun i => liftL r (s i)) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change liftL (inc r) (liftL Nat.succ (s i)) = liftL Nat.succ (liftL r (s i))
        rw [liftLift,liftLift]; rfl
    simp only [liftL,fill,a,h]

private theorem fillFill (t s r) :
    fill s (fill r t) = fill (fun i => fill s (r i)) t := by
  induction t generalizing s r with
  | v => exact fillRise _ _ _
  | ap _ _ _ a b => simp only [fill,a,b]
  | lam _ _ a =>
    have h : (fun i => fill (shiftL s) (shiftL r i)) = shiftL (fun i => fill s (r i)) := by
      funext i
      cases i with
      | zero => exact riseZero _
      | succ i =>
        change fill (shiftL s) (liftL Nat.succ (r i)) = liftL Nat.succ (fill s (r i))
        rw [fillLift,liftFill]; rfl
    simp only [fill,a,h]

private theorem fillPlug (s b x) : fill s (plug b x) = plug (fill (shiftL s) b) (fill s x) := by
  rw [plug,plug,fillFill,fillFill]
  congr 1
  funext i
  cases i with
  | zero => exact (riseZero _).symm
  | succ i =>
    change rise unit (s i) = fill _ (liftL Nat.succ (s i))
    rw [riseZero,fillLift]
    exact (fillId _).symm

private theorem liftFire (s p r b x) :
    liftL s (fire p r b x) = fire p r (liftL (inc s) b) (liftL s x) := by
  simp only [fire,liftRise,plug,liftFill,fillLift]
  congr 2
  funext i
  cases i with
  | zero => exact liftRise _ _ _
  | succ => rfl

private theorem fillFire (s p r b x) :
    fill s (fire p r b x) = fire p r (fill (shiftL s) b) (fill s x) := by
  simp only [fire,fillRise,fillPlug]


def Label.rank (p : Label) : Clock.Rank := ⟨p.level,0⟩

def project : L → Clock.L
  | v p i => .v p.rank i
  | ap p f a => .ap p.rank (project f) (project a)
  | lam p b => .lam p.rank true (project b)

def L.raw (x : L) := (project x).raw

private theorem projectRise (p t) : project (rise p t) = Clock.rise p.rank (project t) := by
  cases t <;> rfl

private theorem projectLift (s t) : project (liftL s t) = Clock.liftL s (project t) := by
  induction t generalizing s <;> simp_all [project,liftL,Clock.liftL]

private theorem projectFill (s t) : project (fill s t) =
    Clock.fill (fun i => project (s i)) (project t) := by
  induction t generalizing s with
  | v => exact projectRise _ _
  | ap _ _ _ i j => simp only [fill,project,Clock.fill,i,j]
  | lam p t i =>
    have h : (fun j => project (shiftL s j)) = Clock.shiftL (fun j => project (s j)) := by
      funext j
      cases j with
      | zero => rfl
      | succ => exact projectLift _ _
    simp only [project,fill,Clock.fill,i,h]

private theorem projectFire (p r b x) : project (fire p r b x) =
    Clock.fire p.rank r.rank true (project b) (project x) := by
  simp only [projectRise,fire,plug,projectFill,Clock.fire,Clock.plug]
  congr 2
  funext i
  cases i with
  | zero => exact projectRise _ _
  | succ => rfl

private theorem rawFire (p r b x) :
    (fire p r b x).raw = inst b.raw x.raw := by
  rw [L.raw,projectFire,Clock.rawFire]
  rfl

private theorem rawRise (p t) : (rise p t).raw = t.raw := by
  cases t <;> rfl

private theorem rawLift (s t) : (liftL s t).raw = ren s t.raw := by
  rw [L.raw,projectLift,Clock.rawLift]
  rfl

inductive Pop : L → Word → L → Prop where
  | beta (p r b x) : Pop (ap p (lam r b) x) r.log (fire p r b x)
  | more {f r g p a q u} : Pop f r g → Pop (ap p g a) q u → Pop (ap p f a) q u

variable {x y z a b t u : L} {p q r : Word} {n : Nat}

theorem Pop.shadow (h : Pop x r y) :
    ∃ k, Clock.Pop (project x) k (project y) ∧ height k ≤ r.length := by
  induction h with
  | beta _ r =>
    rw [projectFire]
    exact ⟨_,.beta ..,r.bounded⟩
  | more _ _ i j =>
    obtain ⟨_,f,_⟩ := i
    obtain ⟨_,p,k⟩ := j
    exact ⟨_,.more f p,k⟩

theorem Pop.turn (h : Pop x r y) : Turn x.raw y.raw := by
  obtain ⟨_,i,_⟩ := h.shadow
  exact i.turn

theorem Pop.unique (h : Pop x p t) (j : Pop x q u) : p = q ∧ t = u := by
  induction h generalizing q u with
  | beta =>
    cases j with
    | beta => exact ⟨rfl,rfl⟩
    | more h => cases h
  | more h _ i j' =>
    cases j with
    | beta => cases h
    | more p q =>
      cases (i p).2
      exact j' q

theorem labelTurn {a b : Tm} (h : Turn a b) (e : x.raw = a) :
    ∃ w y, Pop x w y ∧ y.raw = b := by
  induction h generalizing x with
  | beta =>
    cases x with
    | v | lam => cases e
    | ap p f a =>
      cases f with
      | v | ap => cases e
      | lam =>
        cases e
        exact ⟨_,_,.beta ..,rawFire ..⟩
  | more _ _ i j =>
    cases x with
    | v | lam => cases e
    | ap p f a =>
      cases e
      obtain ⟨_,g,h,rfl⟩ := i (x := f) rfl
      obtain ⟨_,_,d,k⟩ := j (x := ap p g a) rfl
      exact ⟨_,_,.more h d,k⟩

-- Projection of each root event through the two histories.
-- Adapted from EventProjection.lean, retaining the actual lists
-- of permitted histories in place of one numerical ceiling.
section
inductive Batch (n : List Word) : L → L → Prop where
  | var (p i) : Batch n (v p i) (v p i)
  | app {p f g a b} : Batch n f g → Batch n a b → Batch n (ap p f a) (ap p g b)
  | abs {r b d} : Batch n b d → Batch n (lam r b) (lam r d)
  | beta {p r b d x y} : r.log ∈ n → Batch n b d → Batch n x y →
      Batch n (ap p (lam r b) x) (fire p r d y)

inductive Trip (n : List Word) : L → L → Prop where
  | refl (t : L) : Trip n t t
  | step {t u v : L} : Batch n t u → Trip n u v → Trip n t v

variable {f g : L} {m n : List Word}

private theorem Batch.raw (h : Batch n x y) : Par x.raw y.raw := by
  induction h with
  | var => exact .var _
  | app _ _ i j => exact .ap i j
  | abs _ i => exact .lam i
  | beta _ _ _ i j => rw [rawFire]; exact .beta i j

private theorem Batch.refl (n t) : Batch n t t := by
  induction t with
  | v => exact .var _ _
  | ap _ _ _ h k => exact .app h k
  | lam _ _ h => exact .abs h

private theorem Batch.mono (h : Batch n x y) (le : n ⊆ m) : Batch m x y := by
  induction h with
  | var => exact .var _ _
  | app _ _ h k => exact .app h k
  | abs _ h => exact .abs h
  | beta h _ _ i j => exact .beta (le h) i j

private theorem Batch.raise (h : Batch n t u) (p) : Batch n (rise p t) (rise p u) := by
  cases h with
  | var => exact .var _ _
  | app h k => exact .app h k
  | abs h => exact .abs h
  | beta h i j =>
    simp only [fire,riseRise,← catAssoc]
    exact .beta h i j

private theorem Batch.lift (h : Batch n t u) (s) : Batch n (liftL s t) (liftL s u) := by
  induction h generalizing s with
  | var => exact .var _ _
  | app _ _ h k => exact .app (h _) (k _)
  | abs _ h => exact .abs (h _)
  | beta h _ _ i j => rw [liftFire]; exact .beta h (i _) (j _)

private theorem Batch.shift {s t} (h : ∀ i, Batch n (s i) (t i)) : ∀ i, Batch n (shiftL s i) (shiftL t i)
  | 0 => .var _ _
  | i+1 => (h i).lift _

private theorem Batch.subst (h : Batch n a b) {s t} (e : ∀ i, Batch n (s i) (t i)) :
    Batch n (fill s a) (fill t b) := by
  induction h generalizing s t with
  | var => exact (e _).raise _
  | app _ _ i j => exact .app (i e) (j e)
  | abs _ i => exact .abs (i (Batch.shift e))
  | beta h _ _ i j => rw [fillFire]; exact .beta h (i (Batch.shift e)) (j e)

private theorem Batch.fired (h : Batch n a b) (k : Batch n x y) (p r) :
    Batch n (fire p r a x) (fire p r b y) := by
  apply Batch.raise
  apply h.subst
  intro i
  cases i with
  | zero => exact k.raise _
  | succ => exact .var _ _

private theorem Batch.label {s t : Tm} (h : Par s t) (l : L) (e : l.raw = s) :
    ∃ n b, Batch n l b ∧ b.raw = t := by
  induction h generalizing l with
  | var =>
    cases l <;> cases e
    exact ⟨[],_,.var _ _,rfl⟩
  | ap _ _ i j =>
    cases l <;> cases e
    obtain ⟨a,_,p,rfl⟩ := i _ rfl
    obtain ⟨b,_,q,rfl⟩ := j _ rfl
    exact ⟨a++b,_,.app (p.mono (List.subset_append_left ..)) (q.mono (List.subset_append_right ..)),rfl⟩
  | lam _ i =>
    cases l <;> cases e
    obtain ⟨_,_,h,rfl⟩ := i _ rfl
    exact ⟨_,_,.abs h,rfl⟩
  | beta _ _ i j =>
    cases l with
    | v | lam => cases e
    | ap p f a =>
      cases f with
      | v | ap => cases e
      | lam r b =>
        cases e
        obtain ⟨k,_,h,rfl⟩ := i b rfl
        obtain ⟨m,_,g,rfl⟩ := j a rfl
        exact ⟨r.log :: (k ++ m),_,.beta (by simp)
          (h.mono (by intro w i; simp [i])) (g.mono (by intro w i; simp [i])),rawFire ..⟩

theorem Trip.raw (h : Trip n x y) : Red x.raw y.raw := by
  induction h with
  | refl => exact .refl _
  | step p _ ih => exact .step p.raw ih

theorem Trip.mono (h : Trip n x y) (le : n ⊆ m) : Trip m x y := by
  induction h with
  | refl => exact .refl _
  | step p _ ih => exact .step (p.mono le) ih

theorem Trip.label {s t : Tm} (h : Red s t) (l : L) (e : l.raw = s) :
    ∃ n b, Trip n l b ∧ b.raw = t := by
  induction h generalizing l with
  | refl => exact ⟨[],_,.refl _,e⟩
  | step h _ ih =>
    obtain ⟨k,b,g,i⟩ := Batch.label h l e
    obtain ⟨m,_,p,rfl⟩ := ih b i
    exact ⟨k++m,_,.step (g.mono (List.subset_append_left ..)) (p.mono (List.subset_append_right ..)),rfl⟩

private theorem Pop.keep (h : Pop t r u) :
    ∀ ⦃p f a g b⦄, t = ap p f a → Batch n f g → Batch n a b →
      ∃ z, Pop (ap p g b) r z ∧ Batch n u z := by
  induction h with
  | beta =>
    rintro _ _ _ _ _ e h k
    cases e
    cases h with | abs h => exact ⟨_,.beta ..,h.fired k _ _⟩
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
      | beta => exact ik rfl (l.fired s _ _) k
      | more m => cases m

theorem Trip.abs {p : Label} (h : Trip n (lam p b) t) :
    ∃ a, t = lam p a ∧ Trip n b a := by
  generalize e : lam p b = x at h
  induction h generalizing b with
  | refl => cases e; exact ⟨_,rfl,.refl _⟩
  | step h _ ih =>
    cases e
    cases h with | abs h =>
    obtain ⟨_,rfl,k⟩ := ih rfl
    exact ⟨_,rfl,.step h k⟩

/-- Either a projected step disappears, at a history in the given list,
    or the outer application survives throughout, with reductions
    on the two immediate subterms. -/
theorem Trip.projectEvent (h : Trip n t u) (k : Pop t r x) :
    (r ∈ n ∧ Trip n x u) ∨
    (∃ y, Pop u r y ∧ Trip n x y ∧
      ∀ ⦃p f a⦄, t = ap p f a →
        ∃ g b, u = ap p g b ∧ Trip n f g ∧ Trip n a b) := by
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
      | beta => exact .inl ⟨lt,.step (l.fired s _ _) d⟩
      | more m => cases m

end

end RangeH.Marks.Clock.TwoEvent.History

namespace RangeH.Marks.Clock.TwoEvent.History
open RangeH.Marks.Clock.TwoEvent.History.L

variable {x y z a b t u : L} {p q r : Word} {n : List Word}

def Divide (n : List Word) (t u : L) := Trip n t u ∧ ∀ ⦃p f a⦄, t = ap p f a →
    ∃ g b, u = ap p g b ∧ Trip n f g ∧ Trip n a b

theorem noTurn {x y : Tm} (h : Red x y) (s : Sol x) (e : ∀ v, ¬ Turn x v) :
    ∀ v, ¬ Turn y v := by
  obtain ⟨m,_,k⟩ := completeExists (s.fwd h)
  have a : Complete 0 x x := ⟨.nil _,e⟩
  have := (a.project s h k).2.1
  cases k with | intro k g =>
  cases k with
  | nil => exact g
  | next => omega

theorem Trip.finish (p : Trip n x y) (s : Sol x.raw) (e : ∀ v, ¬ Turn x.raw v) :
    Divide n x y := by
  refine ⟨p,?_⟩
  induction p with
  | refl => rintro _ _ _ rfl; exact ⟨_,_,rfl,.refl _,.refl _⟩
  | step h _ i =>
    have k := h.raw.red
    specialize i (s.fwd k) (noTurn k s e)
    rintro _ _ _ rfl
    cases h with
    | app h j =>
      obtain ⟨_,_,rfl,f,g⟩ := i rfl
      exact ⟨_,_,rfl,.step h f,.step j g⟩
    | beta => exact (e _ (.beta _ _)).elim

theorem Trip.var {i : Nat} {l : Label} (p : Trip n (v l i) y) : y = v l i := by
  generalize e : v l i = x at p
  induction p with
  | refl => rfl
  | step h _ ih => cases e; cases h; exact ih rfl

/-- Matching live positions give a dictionary of pairs of words.
    Concatenation and two matching bracket operations extend it to
    all future root events. -/
structure ClosedUnder (R : Word → Word → Prop) : Prop where
  empty : R [] []
  append : ∀ {a b x y}, R a b → R x y → R (a ++ x) (b ++ y)
  bracket : ∀ {p q : Label}, R p.log q.log → ∀ c, R (tick c p).log (tick c q).log

theorem closedEq : ClosedUnder Eq :=
  ⟨rfl,by rintro _ _ _ _ rfl rfl; rfl,by intro _ _ e c; simp [tick,e]⟩

inductive Match (R : Word → Word → Prop) : L → L → Prop where
  | var {p q : Label} (i) : R p.log q.log → Match R (v p i) (v q i)
  | app {p q : Label} {f g a b : L} : R p.log q.log → Match R f g → Match R a b →
      Match R (ap p f a) (ap q g b)
  | abs {p q : Label} {b d : L} : R p.log q.log → Match R b d → Match R (lam p b) (lam q d)
  | erase {x y : L} : (¬ Sol x.raw) → Match R x y

variable {R : Word → Word → Prop}

theorem Match.raw (h : Match R x y) : Approx x.raw y.raw := by
  induction h with
  | var => exact .var _
  | abs _ _ i => exact .abs i
  | app _ _ _ i j => exact .app i j
  | erase h => exact .erase h (by simp)

private theorem Match.prepend (s : ClosedUnder R) (h : Match R x y)
    {p q : Label} (e : R p.log q.log) : Match R (rise p x) (rise q y) := by
  cases h with
  | var _ h => exact .var _ (s.append e h)
  | abs h k => exact .abs (s.append e h) k
  | app h i j => exact .app (s.append e h) i j
  | erase h => exact .erase (by rwa [rawRise])

private theorem Match.lift (h : Match R x y) (r) : Match R (liftL r x) (liftL r y) := by
  induction h generalizing r with
  | var _ h => exact .var _ h
  | abs h _ i => exact .abs h (i _)
  | app h _ _ i j => exact .app h (i _) (j _)
  | erase h => exact .erase (by rw [rawLift]; exact fun k => h (Sol.pullRen k))

private theorem Match.subst (s : ClosedUnder R) (h : Match R a b) {u v : MapL}
    (e : ∀ i, Match R (u i) (v i)) : Match R (fill u a) (fill v b) := by
  induction h generalizing u v with
  | var i h => exact (e _).prepend s h
  | app h _ _ i j => exact .app h (i e) (j e)
  | abs h _ i =>
    apply Match.abs h
    apply i
    intro k
    cases k with
    | zero => exact .var _ s.empty
    | succ k => exact (e k).lift _
  | erase h =>
    apply Match.erase
    rw [L.raw,projectFill,Clock.rawFill]
    exact fun k => h (Sol.pull k)

private theorem Match.fired (s : ClosedUnder R) {p q r d : Label}
    (l : R p.log q.log) (e : R r.log d.log) (h : Match R a b) (k : Match R x y) :
    Match R (fire p r a x) (fire q d b y) := by
  apply Match.prepend s _ (s.append l (s.bracket e false))
  apply h.subst s
  intro i
  cases i with
  | zero => exact k.prepend s (s.bracket e true)
  | succ => exact .var _ s.empty

theorem Match.pop (s : ClosedUnder R) (h : Match R x y) (a : Sol x.raw)
    (p : Pop x r u) : ∃ q z, Pop y q z ∧ R r q ∧ Match R u z := by
  induction p generalizing y with
  | beta =>
    cases h with
    | erase h => exact (h a).elim
    | app h b x =>
      cases b with
      | erase u => exact (u a.left).elim
      | abs e k => exact ⟨_,_,.beta ..,e,Match.fired s h e k x⟩
  | more l _ i j =>
    cases h with
    | erase h => exact (h a).elim
    | app h b x =>
      obtain ⟨_,_,d,_,e⟩ := i b a.left
      obtain ⟨_,_,f,k,m⟩ := j (.app h e x) (a.fwd l.turn.red.apL)
      exact ⟨_,_,.more d f,k,m⟩

end RangeH.Marks.Clock.TwoEvent.History
