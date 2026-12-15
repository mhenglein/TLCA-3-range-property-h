import extension.TwoEventDetour

/- With singleton initial names each paired word has length
   within a fixed factor of its mate, on every future run. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index
open RangeH.Marks.Clock.TwoEvent.History.L

def Rich : L → Prop
  | v p _ => 0 < p.log.length
  | lam p b => 0 < p.log.length ∧ Rich b
  | ap p f a => 0 < p.log.length ∧ Rich f ∧ Rich a

def Limit (n : Nat) : L → Prop
  | v p _ => p.log.length ≤ n
  | lam p b => p.log.length ≤ n ∧ Limit n b
  | ap p f a => p.log.length ≤ n ∧ Limit n f ∧ Limit n a

def Ratio (n : Nat) (p q : Word) :=
  p.length ≤ n * q.length ∧ q.length ≤ n * p.length

variable {n m : Nat} {x y a b : L} {P : List Word} {p q : Label}

theorem richName (n t) : Rich (name n t) := by
  induction t generalizing n <;> simp_all [Rich,name,base]

private theorem richer (r : Rich x) (p : Label) : Rich (rise p x) := by
  cases x with
  | v => simp [rise,Rich,cat] at *; omega
  | lam =>
    refine ⟨?_,r.2⟩
    have := r.1
    simp only [cat,List.length_append]
    omega
  | ap =>
    refine ⟨?_,r.2⟩
    have := r.1
    simp only [cat,List.length_append]
    omega

private theorem rename (r : Rich x) (s) : Rich (liftL s x) := by
  induction x generalizing s <;> simp_all [Rich,liftL]

private theorem richerAt (e : 0 < p.log.length) (h : Rich x ∨ ∃ i, x = fresh i) :
    Rich (rise p x) := by
  rcases h with h|⟨i,rfl⟩
  · exact richer h _
  simp [rise,Rich,unit,cat,base,e]

private theorem insert (h : Rich x) {s : MapL} (w : ∀ i, Rich (s i) ∨ ∃ j, s i = fresh j) :
    Rich (fill s x) := by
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

private theorem reduce (e : Batch P x y) (h : Rich x) : Rich y := by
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

theorem Rich.red (h : Rich x) (e : Trip P x y) : Rich y := by
  induction e with
  | refl => exact h
  | step l _ i => exact i (reduce l h)

theorem Limit.mono (h : Limit n x) (l : n ≤ m) : Limit m x := by
  induction x <;> simp_all [Limit] <;> omega

theorem finite (x) : ∃ k, Limit k x := by
  induction x with
  | v => exact ⟨_,Nat.le_refl _⟩
  | lam p b i =>
    obtain ⟨k,h⟩ := i
    exact ⟨p.log.length+k,by omega,h.mono (by omega)⟩
  | ap p f a i j =>
    obtain ⟨k,h⟩ := i
    obtain ⟨l,w⟩ := j
    exact ⟨p.log.length+k+l,by omega,h.mono (by omega),w.mono (by omega)⟩

theorem ratioClosed (k : 1 ≤ n) : ClosedUnder (Ratio n) := by
  refine ⟨by simp [Ratio],?_,?_⟩
  · intro a b x y h e
    simp only [Ratio,List.length_append,Nat.mul_add] at *
    exact ⟨Nat.add_le_add h.1 e.1,Nat.add_le_add h.2 e.2⟩
  intro p q e c
  simp only [Ratio,tick,List.length_cons,List.length_append,List.length_nil,
    Nat.mul_add,Nat.mul_one] at *
  omega

private theorem pair (e : 0 < p.log.length) (d : 0 < q.log.length)
    (a : p.log.length ≤ n) (b : q.log.length ≤ n) : Ratio n p.log q.log :=
  ⟨Nat.le_trans a (by simpa using Nat.mul_le_mul_left n d),
    Nat.le_trans b (by simpa using Nat.mul_le_mul_left n e)⟩

theorem controlled {R} (h : Match R x y) (a : Rich x) (b : Rich y)
    (i : Limit n x) (j : Limit n y) : Match (Ratio n) x y := by
  induction h with
  | var => exact .var _ (pair a b i j)
  | abs _ _ u => exact .abs (pair a.1 b.1 i.1 j.1) (u a.2 b.2 i.2 j.2)
  | app _ _ _ u v =>
    exact .app (pair a.1 b.1 i.1 j.1) (u a.2.1 b.2.1 i.2.1 j.2.1) (v a.2.2 b.2.2 i.2.2 j.2.2)
  | erase h => exact .erase h

end RangeH.Marks.Clock.TwoEvent.History.Index
