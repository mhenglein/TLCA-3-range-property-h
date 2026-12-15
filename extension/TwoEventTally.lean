import extension.TwoEventIndependent
import extension.Pruning
import extension.Captured

/- The count at a fixed lambda name accounts also for the
   fired copy. A contraction may duplicate any lambda-free term. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index.Origin
open RangeH.Marks.Clock.TwoEvent.History.L

theorem slots_mark (n t) : slots (mark n t) = List.range' (n+5) (arity t) := by
  induction t generalizing n with
  | v => rfl
  | ap f a i j =>
    rw [mark,slots,i,j,arity,show n + arity f + 5 = n+5+1*arity f by omega,List.range'_append]
  | lam b i =>
    rw [mark,slots,i,arity]
    change (n+5) :: _ = (n+5) :: _
    rw [show n+1+5=n+5+1 by omega]

theorem start (t) : (available (mark 0 t)).Nodup := by
  rw [available,slots_mark,List.nodup_append]
  refine ⟨by decide,List.nodup_range',?_⟩
  intro a h b e
  obtain ⟨i,_,k⟩ := List.mem_range'.mp e
  simp at h
  omega

def tally (k : Nat) (x : L) := (slots x).count k
def delta (k j : Nat) := if k = j then 1 else 0

theorem tallyLam (k p x) : tally k (lam p x) = delta k (tag p.log) + tally k x := by
  simp only [tally,slots,List.count_cons,delta,beq_iff_eq]; split <;> split <;> omega

theorem tallyApp (k f p x) : tally k (ap p f x) = tally k f + tally k x := by
  simp [tally,slots]

private theorem through (k p x) (r : Rich x) : tally k (rise p x) = tally k x := by
  cases x with
  | v | ap => rfl
  | lam q b => rw [rise,tallyLam,tallyLam,cat,tagAppend _ r.1]


private theorem moved (k r t) : tally k (liftL r t) = tally k t := by
  induction t generalizing r with
  | v => rfl
  | lam _ _ h => rw [liftL,tallyLam,tallyLam,h]
  | ap _ _ _ i j => rw [liftL,tallyApp,tallyApp,i,j]

private theorem richLift {x} (g : Rich x) (r) : Rich (liftL r x) := by
  induction x generalizing r <;> simp_all [Rich,liftL]

private theorem richRaise {y} (h : Rich y) (p : Label) : Rich (rise p y) := by
  cases y with
  | v => simp [Rich,rise,cat] at *; omega
  | lam => exact ⟨by have := h.1; simp only [cat,List.length_append]; omega,h.2⟩
  | ap => exact ⟨by have := h.1; simp only [cat,List.length_append]; omega,h.2⟩

private theorem effect (k n m : Nat) (s : MapL) (b : L)
    (h : ∀ i, tally k (s i) = if n = i then m else 0)
    (t : ∀ i, Rich (s i) ∨ ∃ j, s i = fresh j) :
    tally k (fill s b) = tally k b + uses n b.raw * m := by
  induction b generalizing n s with
  | v p i =>
    change tally k (rise p (s i)) = 0 + uses n (Tm.v i) * m
    have d : tally k (rise p (s i)) = tally k (s i) := by
      rcases t i with a|⟨j,e⟩
      · exact through _ _ _ a
      rw [e]; rfl
    rw [d,h,uses]
    split <;> simp
  | ap p f a i j =>
    change tally k (ap p (fill s f) (fill s a)) = _ + uses n (Tm.ap f.raw a.raw) * m
    rw [tallyApp,tallyApp,uses,i n s h t,j n s h t,Nat.add_mul]
    omega
  | lam p b i =>
    have a : ∀ j, tally k (shiftL s j) = if n+1 = j then m else 0 := by
      intro j
      cases j with
      | zero => rfl
      | succ j =>
        change tally k (liftL Nat.succ (s j)) = _
        simp [moved,h]
    have v : ∀ j, Rich (shiftL s j) ∨ ∃ i, shiftL s j = fresh i := by
      intro j
      cases j with
      | zero => exact .inr ⟨0,rfl⟩
      | succ j =>
        rcases t j with g|⟨l,d⟩
        · exact .inl (richLift g _)
        exact .inr ⟨l+1,by change liftL Nat.succ (s j) = _; rw [d]; rfl⟩
    change tally k (lam p (fill (shiftL s) b)) = _ + uses n (Tm.lam b.raw) * m
    rw [tallyLam,tallyLam,uses,i _ _ a v,Nat.add_assoc]

private theorem empty (k) (x : L) (h : arity x.raw = 0) : tally k x = 0 := by
  induction x with
  | v => rfl
  | lam p b => change arity b.raw + 1 = 0 at h; omega
  | ap p f a i j =>
    change arity f.raw + arity a.raw = 0 at h
    rw [tallyApp,i (by omega),j (by omega)]

def Light (b a : Tm) := uses 0 b ≤ 1 ∨ arity a = 0

theorem fireBound (k p r) (x y : L) (t : Typed x) (v : Typed y) (h : Light x.raw y.raw) :
    tally k (fire p r x y) + delta k (tag r.log) ≤ tally k (ap p (lam r x) y) := by
  let z := tick true r
  have d := effect k 0 (tally k y) (consL (rise z y) fresh) x
    (by intro i; cases i with
        | zero => exact through k _ y v.rich
        | succ i => rfl)
    (by intro i; cases i with
        | zero => exact .inl (richRaise v.rich z)
        | succ i => exact .inr ⟨i,rfl⟩)
  rw [fire,through _ _ _ (t.plugged v _).rich,plug,d,tallyApp,tallyLam]
  rcases h with h|h
  · have := Nat.mul_le_mul_right (tally k y) h
    omega
  rw [empty k y h,Nat.mul_zero]
  omega

end RangeH.Marks.Clock.TwoEvent.History.Index.Origin
