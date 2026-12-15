import extension.TwoEventConflict

/- Keep a distinct name for each lambda. All applications
   and variables may have the same name. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index.Origin
open RangeH.Marks.Clock.TwoEvent.History.L

def tag (w : Word) := w.getLast?.getD 0

def Typed : L → Prop
  | v p _ => tag p.log = 4
  | ap p f a => tag p.log = 4 ∧ Typed f ∧ Typed a
  | lam p b => 5 ≤ tag p.log ∧ Typed b

def arity : Tm → Nat
  | .v _ => 0
  | .ap f a => arity f + arity a
  | .lam b => arity b + 1

def mark (n : Nat) : Tm → L
  | .v i => v (base [4]) i
  | .ap f a => ap (base [4]) (mark n f) (mark (n+arity f) a)
  | .lam b => lam (base [n+5]) (mark (n+1) b)

theorem mark.typed (n t) : Typed (mark n t) := by
  induction t generalizing n with
  | v => rfl
  | ap _ _ i j => exact ⟨rfl,i _,j _⟩
  | lam _ i => exact ⟨Nat.le_add_left _ _,i _⟩

@[simp] theorem mark.raw (n t) : (mark n t).raw = t := by
  induction t generalizing n with
  | v => rfl
  | ap f a i j =>
    exact (congrArg (fun g => Tm.ap g (mark (n+arity f) a).raw) (i _)).trans (congrArg (Tm.ap _) (j _))
  | lam _ i => exact congrArg Tm.lam (i _)

theorem mark.same (n t) : Match Eq (mark n t) (mark n t) := by
  induction t generalizing n with
  | v => exact .var _ rfl
  | ap _ _ i j => exact .app rfl (i _) (j _)
  | lam _ i => exact .abs rfl (i _)

variable {x y : L} {P : List Word} {p q : Label} {w : Word}

private theorem positive (e : 0 < tag w) : 0 < w.length := by
  cases w with
  | nil => exact False.elim (Nat.lt_irrefl _ e)
  | cons => exact Nat.zero_lt_succ _

theorem Typed.rich (t : Typed x) : Rich x := by
  induction x with
  | v p => exact positive (by change tag p.log = 4 at t; rw [t]; decide)
  | ap _ _ _ i j => exact ⟨positive (by rw [t.1]; decide),i t.2.1,j t.2.2⟩
  | lam _ _ i => exact ⟨positive (Nat.lt_of_lt_of_le (by decide) t.1),i t.2⟩

theorem tagAppend (u : Word) (e : 0 < w.length) : tag (u ++ w) = tag w := by
  cases w with
  | nil => cases e
  | cons a b =>
    unfold tag
    rw [List.getLast?_append]
    cases h : (a::b).getLast? <;> simp_all

private theorem richer (h : Typed x) (p : Label) : Typed (rise p x) := by
  have r := h.rich
  cases x with
  | v => change tag (p.log ++ _) = _; rw [tagAppend _ r]; exact h
  | lam => exact ⟨by simp only [cat,tagAppend _ r.1]; exact h.1,h.2⟩
  | ap => exact ⟨by simp only [cat,tagAppend _ r.1]; exact h.1,h.2⟩

private theorem rename (r : Typed x) (s) : Typed (liftL s x) := by
  induction x generalizing s <;> simp_all [Typed,liftL]

private theorem richerAt (e : tag p.log = 4) (h : Typed x ∨ ∃ i, x = fresh i) :
    Typed (rise p x) := by
  rcases h with h|⟨i,rfl⟩
  · exact richer h _
  simp [rise,Typed,unit,cat,base,e]

private theorem insert (h : Typed x) {s : MapL} (w : ∀ i, Typed (s i) ∨ ∃ j, s i = fresh j) :
    Typed (fill s x) := by
  induction x generalizing s with
  | v p i => exact richerAt h (w i)
  | ap _ _ _ i j => exact ⟨h.1,i h.2.1 w,j h.2.2 w⟩
  | lam _ _ i =>
    refine ⟨h.1,i h.2 ?_⟩
    intro n
    cases n with
    | zero => exact .inr ⟨0,rfl⟩
    | succ n =>
      rcases w n with v|⟨j,v⟩
      · exact .inl (rename v _)
      exact .inr ⟨j+1,by change liftL Nat.succ (s n) = _; rw [v]; rfl⟩

private theorem reduce (e : Batch P x y) (h : Typed x) : Typed y := by
  induction e with
  | var => exact h
  | abs _ i => exact ⟨h.1,i h.2⟩
  | app _ _ i j => exact ⟨h.1,i h.2.1,j h.2.2⟩
  | beta _ _ _ i j =>
    unfold fire plug
    apply richer
    apply insert (i h.2.1.2)
    intro n
    cases n with
    | zero => exact .inl (richer (j h.2.2) _)
    | succ i => exact .inr ⟨i,rfl⟩

theorem Typed.plugged (h : Typed x) (e : Typed y) (p : Label) :
    Typed (plug x (rise p y)) := by
  apply insert h
  intro i
  cases i with
  | zero => exact .inl (richer e _)
  | succ i => exact .inr ⟨i,rfl⟩

theorem Typed.red (h : Typed x) (e : Trip P x y) : Typed y := by
  induction e with
  | refl => exact h
  | step l _ i => exact i (reduce l h)

end RangeH.Marks.Clock.TwoEvent.History.Index.Origin
