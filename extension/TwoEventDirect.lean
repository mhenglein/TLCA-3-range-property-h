import extension.TwoEventMonotone

/- At every terminal lambda of a block its own parameter heads a
   nonempty application spine. Root history lengths cannot decrease. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index

def headZero : Tm → Prop
  | .v i => i = 0
  | .ap f _ => headZero f
  | .lam _ => False

def returns : Tm → Prop
  | .v _ => False
  | .lam _ => True
  | .ap f _ => headZero f

def Direct : Tm → Prop
  | .v _ => True
  | .lam b => returns b ∧ Direct b
  | .ap f a => Direct f ∧ Direct a

variable {s : Env} {r : Nat → Nat} {u v : Tm}

private theorem renameHead (h : headZero u) (a : r 0 = 0) : headZero (ren r u) := by
  induction u with
  | v i => change i = 0 at h; subst i; exact a
  | ap _ _ i _ => exact i h
  | lam => exact False.elim h

private theorem returnRen (h : returns u) (a : r 0 = 0) : returns (ren r u) := by
  cases u with
  | v => exact False.elim h
  | ap => exact renameHead h a
  | lam => exact True.intro

theorem Direct.rename (h : Direct u) (r) : Direct (ren r u) := by
  induction u generalizing r with
  | v => exact True.intro
  | lam _ i => exact ⟨returnRen h.1 rfl,i h.2 _⟩
  | ap _ _ i j => exact ⟨i h.1 _,j h.2 _⟩

private theorem subHead (h : headZero u) (a : s 0 = Tm.v 0) : headZero (sub s u) := by
  induction u with
  | v i => change i = 0 at h; subst i; rw [sub,a]; rfl
  | ap _ _ i _ => exact i h
  | lam => exact False.elim h

private theorem returnSub (h : returns u) (a : s 0 = Tm.v 0) : returns (sub s u) := by
  cases u with
  | v => exact False.elim h
  | ap => exact subHead h a
  | lam => exact True.intro

theorem Direct.supply (h : Direct u) (a : ∀ i, Direct (s i)) : Direct (sub s u) := by
  induction u generalizing s with
  | v i => exact a i
  | ap _ _ i j => exact ⟨i h.1 a,j h.2 a⟩
  | lam _ i =>
    refine ⟨returnSub h.1 rfl,i h.2 ?_⟩
    intro n
    cases n with
    | zero => exact True.intro
    | succ k => exact (a k).rename _

theorem Direct.reduce (h : Direct u) (p : Turn u v) : Direct v := by
  induction p with
  | beta =>
    apply Direct.supply h.1.2
    intro n
    cases n
    · exact h.2
    exact True.intro
  | more _ _ i j => exact j ⟨i h.1,h.2⟩

open RangeH.Marks.Clock.TwoEvent.History.L

def topSize : L → Nat
  | .v p _ | .lam p _ | .ap p _ _ => p.log.length

def spine : L → Nat
  | .v p _ | .lam p _ => p.log.length
  | .ap p f _ => p.log.length + spine f

variable {x y z a b : L} {p q l : Label} {w t : Word} {m : Nat}

private theorem headLe (x) : topSize x ≤ spine x := by
  cases x <;> simp [spine,topSize]

private theorem raised (p r : Label) (b a : L) :
    p.log.length + r.log.length ≤ topSize (fire p r b a) := by
  unfold fire
  cases plug b (rise (tick true r) a) <;> simp [rise,topSize,cat,tick] <;> omega

theorem measured (h : Pop (ap p x a) w y) :
    spine x ≤ w.length ∧ p.log.length + w.length ≤ topSize y := by
  generalize k : ap p x a = t at h
  induction h generalizing p x a with
  | beta _ r b t =>
    cases k
    exact ⟨Nat.le_refl _,raised ..⟩
  | @more f r g v b u q a z i j =>
    cases k
    obtain ⟨d,e⟩ := j rfl
    have l : spine f ≤ topSize g := by
      cases f with
      | v | lam => cases a
      | ap =>
        obtain ⟨p,h⟩ := i rfl
        rw [spine]
        omega
    exact ⟨Nat.le_trans l (Nat.le_trans (headLe _) d),e⟩

private theorem entry (h : headZero x.raw) (p : Label) (a : L) :
    p.log.length ≤ spine (plug x (rise (tick true p) a)) := by
  induction x with
  | v l i =>
    change i = 0 at h
    subst i
    change _ ≤ spine (rise l (rise (tick true p) a))
    exact Nat.le_trans (by cases a <;> simp [rise,topSize,cat,tick] <;> omega) (headLe _)
  | lam => exact False.elim h
  | ap _ _ _ i _ => rw [plug,fill,spine]; exact Nat.le_add_left_of_le (i h)

theorem directRise (h : Direct x.raw) : Rising x := by
  intro w t y z a b
  induction a with
  | beta p r u v =>
    cases u with
    | v => exact False.elim h.1.1
    | lam => cases b
    | ap =>
      exact Nat.le_trans (entry h.1.1 r v) (measured b).1
  | more e _ _ j => exact j ⟨Direct.reduce h.1 e.turn,h.2⟩ b

theorem staysDirect (h : Direct x.raw) (p : Visit m x y) : Direct y.raw := by
  induction p with
  | here => exact h
  | pop _ a _ i => exact i.reduce a.turn
  | left _ i => exact i.1
  | right _ i => exact i.2
  | under _ i => exact i.2

theorem direct (h : Direct u) : ¬ Tied u := by
  have e : Direct (name 0 u).raw := by rwa [name.raw]
  have t := monotone (richName 0 u) (fun _ _ l => directRise (staysDirect e l))
  rwa [name.raw] at t

end RangeH.Marks.Clock.TwoEvent.History.Index
