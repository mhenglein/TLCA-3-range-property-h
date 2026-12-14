import extension.Rate
import extension.HeadClocks

/- Comparing a finite number of parallel steps on one side with
   complete developments on the other. An imbalance in one direction
   can be cancelled by the reverse comparison. -/
namespace RangeH.Marks
open Frontier

variable {a b c x y z : Tm} {m n p q : Nat}

/-- At most n parallel steps. Par includes the identity. -/
inductive Rounds : Nat → Tm → Tm → Prop where
  | nil (t) : Rounds 0 t t
  | step {t u v n} : Par t u → Rounds n u v → Rounds (n+1) t v

theorem Rounds.red (r : Rounds n a b) : Red a b := by
  induction r with
  | nil => exact .refl _
  | step p _ ih => exact .step p ih

theorem Rounds.trans (r : Rounds m a b) (s : Rounds n b c) : Rounds (m+n) a c := by
  induction r with
  | nil => rw [Nat.zero_add]; exact s
  | step p _ ih => rw [Nat.succ_add]; exact .step p (ih s)

theorem Rounds.develop (r : Rounds m a b) (n) : Rounds m (passes n a) (passes n b) := by
  induction r with
  | nil => exact .nil _
  | step p _ ih => exact .step (passPar p n) ih

/-- Reverse the order of the steps, completing each triangle. -/
theorem Rounds.complement (r : Rounds m a b) : Rounds m b (passes m a) := by
  induction r with
  | nil => exact .nil _
  | @step a b c n p _ ih =>
    exact ih.trans (n := 1) (.step (passPar (Par.complete_of_par p) n) (.nil _))

theorem Rounds.cofinal (r : Rounds n a b) : Red b (passes n a) := r.complement.red

theorem Rounds.left (e : Approx a b) (r : Rounds n a c) :
    ∃ z, Rounds n b z ∧ Approx c z := by
  induction r generalizing b with
  | nil => exact ⟨_,.nil _,e⟩
  | step p _ ih =>
    obtain ⟨_,s,f⟩ := copyLeft e p
    obtain ⟨_,t,d⟩ := ih f
    exact ⟨_,.step s t,d⟩

theorem Rounds.right (e : Approx a b) (r : Rounds n b c) :
    ∃ x, Rounds n a x ∧ Approx x c := by
  induction r generalizing a with
  | nil => exact ⟨_,.nil _,e⟩
  | step p _ ih =>
    obtain ⟨_,s,f⟩ := copyRight e p
    obtain ⟨_,t,d⟩ := ih f
    exact ⟨_,.step s t,d⟩

private theorem counted (h : Red a b) : ∃ m, Rounds m a b := by
  induction h with
  | refl => exact ⟨0,.nil _⟩
  | step p _ ih =>
    obtain ⟨_,t⟩ := ih
    exact ⟨_,.step p t⟩

/-- A directed comparison with an explicit parallel budget m on
    the left and n complete passes on the right. -/
def Timed (m n : Nat) (a b : Tm) := ∃ x, Rounds m a x ∧ Approx x (passes n b)

theorem timedCriterion : Below a b ↔ ∃ m n, Timed m n a b := by
  constructor
  · intro h
    obtain ⟨_,_,r,s,e⟩ := h.directed
    obtain ⟨n,t⟩ := s.cofinal
    obtain ⟨_,u,d⟩ := followRight e t
    obtain ⟨m,k⟩ := counted (r.trans u)
    exact ⟨m,n,_,k,d⟩
  · rintro ⟨_,_,_,r,e⟩
    exact Directed.below ⟨_,_,r.red,passesRed _ _,e⟩

/-- Align the middle reductions by developing the second witness n times. -/
private theorem align (l : Timed m n a b) (r : Timed p q b c) :
    ∃ x y, Rounds (m+p) a x ∧ Red b y ∧ Approx x y ∧ Approx y (passes (n+q) c) := by
  obtain ⟨_,h,e⟩ := l
  obtain ⟨_,k,d⟩ := r
  obtain ⟨_,t,u⟩ := Rounds.right e (k.develop n)
  rw [passesSum]
  exact ⟨_,_,h.trans t,(passesRed b n).trans (k.develop n).red,u,passesApprox d n⟩

theorem Timed.trans (l : Timed m n a b) (r : Timed p q b c) :
    Timed (m+p) (n+q) a c := by
  obtain ⟨_,_,t,_,u,d⟩ := align l r
  exact ⟨_,t,approxTrans u d⟩

private theorem afterPasses (le : m ≤ n) (r : Rounds m a b) : Red b (passes n a) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm,passesSum]
  exact r.cofinal.trans (passesRed _ _)

/-- Mutual comparison forces H-equality whenever the total number
    of left steps fits the total number of right passes. -/
theorem balanced (l : Timed m n a b) (r : Timed p q b a) (le : m+p ≤ n+q) : H a b := by
  obtain ⟨_,_,t,w,u,d⟩ := align l r
  exact t.red.eqH.trans ((intervalOfRed u d (.inl (afterPasses le t))).trans w.eqH.symm)

theorem Timed.iterate (h : Timed m n a a) (k) : Timed (k*m) (k*n) a a := by
  induction k with
  | zero => rw [Nat.zero_mul,Nat.zero_mul]; exact ⟨_,.nil _,.refl _ _⟩
  | succ k ih => rw [Nat.succ_mul,Nat.succ_mul]; exact ih.trans h

/-- One strict saving on a return to a suffices. Repeating that
    return pays for any fixed excess in the two comparisons. -/
theorem savingCriterion (l : Below a b) (r : Below b a)
    (h : Timed m n a a) (lt : m < n) : H a b := by
  obtain ⟨i,j,s⟩ := timedCriterion.mp l
  obtain ⟨k,t,u⟩ := timedCriterion.mp r
  have e := Nat.mul_le_mul_left (i+k) lt
  rw [Nat.mul_succ] at e
  exact balanced ((h.iterate (i+k)).trans s) u (by omega)

theorem passRounds (n) (a) : Rounds n a (passes n a) := by
  induction n generalizing a with
  | zero => exact .nil _
  | succ _ ih => exact .step (Par.complete_refl _) (ih _)

/-- For a structural pair a reverse comparison at matching budgets
    is equivalent to a two-sided match at that very development. -/
theorem timedTwin (e : Approx x z) (n) :
    Timed n n z x ↔ Twin (passes n x) (passes n z) := by
  constructor
  · rintro ⟨_,r,k⟩
    have p := passesApprox e n
    have t := comparableTwin (approxTrans k p) (.inl r.cofinal)
    exact (twinInterval k p t).flip.trans t
  · intro h
    exact ⟨_,passRounds _ _,forgetTwin h.flip⟩

/-- The dual budget. The left side takes n complete passes while
    the right takes at most m parallel steps. -/
def Dual (m n : Nat) (a b : Tm) := ∃ y, Rounds m b y ∧ Approx (passes n a) y

/-- A return can overshoot its target in the favourable direction.
    Compare the upper endpoint a back to the lower endpoint b. -/
def Return (m n : Nat) (a b : Tm) := Timed m n a b ∨ Dual m n a b

theorem Return.develop (h : Return m n a b) (k) : Return m n (passes k a) (passes k b) := by
  have sw (t) : passes k (passes n t) = passes n (passes k t) := by
    rw [← passesSum,Nat.add_comm,passesSum]
  rcases h with ⟨_,r,e⟩ | ⟨_,r,e⟩
  · exact .inl ⟨_,r.develop k,by rw [← sw]; exact passesApprox e _⟩
  · exact .inr ⟨_,r.develop k,by rw [← sw]; exact passesApprox e _⟩

theorem Timed.complement (h : Timed (n+p) n a b) :
    Dual (n+p) p (passes n a) (passes n b) := by
  obtain ⟨_,r,e⟩ := h
  obtain ⟨_,k,g⟩ := Rounds.left e r.complement
  exact ⟨_,k,by rw [← passesSum,Nat.add_comm]; exact g⟩

theorem Dual.complement (h : Dual (n+p) n a b) :
    Timed (n+p) p (passes n a) (passes n b) := by
  obtain ⟨_,r,e⟩ := h
  obtain ⟨_,k,g⟩ := Rounds.right e r.complement
  exact ⟨_,k,by rw [← passesSum,Nat.add_comm]; exact g⟩

theorem Return.twin (e : Approx x z) (h : Return m n z x) (le : m ≤ n) :
    Twin (passes n x) (passes n z) := by
  have p := passesApprox e n
  rcases h with ⟨_,r,k⟩ | ⟨_,r,k⟩
  · have t := comparableTwin (approxTrans k p) (.inl (afterPasses le r))
    exact (twinInterval k p t).flip.trans t
  · exact twinInterval p k (comparableTwin (approxTrans p k) (.inr (afterPasses le r)))

private theorem passesLe (h : m ≤ n) (t) : Red (passes m t) (passes n t) :=
  afterPasses h (passRounds m t)

/-- If m steps suffice with any target count n ≥ m, the
    endpoints match after m complete developments already. -/
theorem Return.early (e : Approx x z) (h : Return m n z x) (le : m ≤ n) :
    Twin (passes m x) (passes m z) := by
  have d := h.twin e le
  have f := passesApprox e m
  rcases h with ⟨_,r,k⟩ | ⟨_,r,k⟩
  · have t := comparableTwin (approxTrans k (passesApprox e n)) (.inl (afterPasses le r))
    have b := twinBetween t r.cofinal (passesLe le z)
    have g := b.flip.trans (t.trans d.flip)
    exact twinInterval f (forgetTwin g)
      (comparableTwin (approxTrans f (forgetTwin g)) (.inl (passesLe le x)))
  · have t := comparableTwin (approxTrans (passesApprox e n) k) (.inr (afterPasses le r))
    have b := twinBetween t.flip r.cofinal (passesLe le x)
    have g := d.flip.trans (t.trans b)
    have a := comparableTwin (approxTrans (forgetTwin g) f) (.inr (passesLe le z))
    exact g.flip.trans a

theorem Return.initial (e : Approx x z) (h : Return m 0 z x) : Twin x z := by
  rcases h with ⟨_,r,k⟩ | ⟨_,r,k⟩
  · have t := comparableTwin (approxTrans k e) (.inr r.red)
    exact (twinInterval k e t).flip.trans t
  · exact twinInterval e k (comparableTwin (approxTrans e k) (.inl r.red))

theorem Return.one (e : Approx x z) (h : Return m n z x) (le : m ≤ 1) :
    Twin (pass x) (pass z) := by
  obtain _ | m := m
  · exact (h.develop 1).early (passesApprox e 1) (Nat.zero_le _)
  have eq : m = 0 := by omega
  subst m
  cases n with
  | zero => exact (h.develop 1).initial (passesApprox e 1)
  | succ _ => exact h.early e (by omega)

theorem shortReturn (e : Approx x y) (d : Approx y z)
    (r : Return m n z x) (le : m ≤ n) : H x y := by
  have u := twinInterval (passesApprox e n) (passesApprox d n)
    (r.twin (approxTrans e d) le)
  exact (passesRed x n).eqH.trans (u.eqH.trans (passesRed y n).eqH.symm)

theorem zeroReturn (e : Approx x y) (d : Approx y z) (h : Return m 0 z x) : H x y :=
  (twinInterval e d (h.initial (approxTrans e d))).eqH

/-- In a minimal counterexample both ways of counting the same
    comparison are realised with complementary positive offsets.
    No simultaneous development admits a shorter return. -/
structure Tight (n p : Nat) (x z : Tm) : Prop where
  pos : 0 < n
  other : 0 < p
  down : Timed (n+p) n z x
  up : Dual (n+p) p z x
  minimal : ∀ k m q, m < n+p → ¬ Return m q (passes k z) (passes k x)

theorem Tight.disagree (t : Tight n p x z) (k) : ¬ Twin (passes k x) (passes k z) := by
  intro h
  exact t.minimal k 0 0 (Nat.add_pos_left t.pos _) (.inl ⟨_,.nil _,forgetTwin h.flip⟩)

private theorem offset (h : Return (n+p) n z x) :
    (Timed (n+p) n (passes n z) (passes n x) ∧ Dual (n+p) p (passes n z) (passes n x)) ∨
    (Timed (p+n) p (passes n z) (passes n x) ∧ Dual (p+n) n (passes n z) (passes n x)) := by
  rcases h with d|d
  · refine .inl ⟨?_,d.complement⟩
    obtain ⟨_,r,k⟩ := d
    exact ⟨_,r.develop n,passesApprox k n⟩
  · rw [Nat.add_comm p n]
    refine .inr ⟨d.complement,?_⟩
    obtain ⟨_,r,k⟩ := d
    exact ⟨_,r.develop n,passesApprox k n⟩

theorem tightCriterion : AntisymmetricH ↔
    ∀ x y z n p, Closed x → Closed y → Closed z →
      Approx x y → Approx y z → Tight n p x z → H x y := by
  constructor
  · intro h x y z n p _ _ _ e d t
    have bz := timedCriterion.mpr ⟨_,_,t.down⟩
    exact h _ _ (Directed.below ⟨_,_,.refl _,.refl _,e⟩)
      ((Directed.below ⟨_,_,.refl _,.refl _,d⟩).trans bz)
  · intro h
    have aux (m n x y z) (cx : Closed x) (cy : Closed y) (cz : Closed z)
        (e : Approx x y) (d : Approx y z) (r : Return m n z x) : H x y := by
      induction m using Nat.strongRecOn generalizing n x y z with
      | ind m ih =>
        by_cases le : m ≤ n
        · exact shortReturn e d r le
        cases Nat.eq_zero_or_pos n with
        | inl zero => subst n; exact zeroReturn e d r
        | inr pos =>
          obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ m by omega)
          have other : 0 < p := by omega
          apply Classical.byContradiction
          intro ne
          have advance (i) : ¬ H (passes i x) (passes i y) := fun u =>
            ne ((passesRed x i).eqH.trans (u.trans (passesRed y i).eqH.symm))
          have minimal (k m q) (lt : m < n+p) :
              ¬ Return m q (passes k (passes n z)) (passes k (passes n x)) := by
            rw [← passesSum,← passesSum]
            intro u
            exact advance _ (ih _ lt q _ _ _ ((passesRed _ _).bdd cx)
              ((passesRed _ _).bdd cy) ((passesRed _ _).bdd cz)
              (passesApprox e _) (passesApprox d _) u)
          apply advance n
          have run := fun i j => h _ _ _ i j ((passesRed x n).bdd cx)
            ((passesRed y n).bdd cy) ((passesRed z n).bdd cz) (passesApprox e n) (passesApprox d n)
          rcases offset r with ⟨t,u⟩ | ⟨t,u⟩
          · exact run n p ⟨pos,other,t,u,minimal⟩
          exact run p n ⟨other,pos,t,u,fun k m q lt => minimal k m q (by omega)⟩
    apply passCriterion.mpr
    intro x y z n cx cy cz e d r
    obtain ⟨_,t⟩ := counted r
    exact aux _ n _ _ _ cx cy cz e d (.inl ⟨_,t,.refl _ _⟩)

end RangeH.Marks
