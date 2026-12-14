import extension.Plans

/- The height of the structural order on supports. Count only steps
   whose endpoints never agree by simultaneous development. -/
namespace RangeH.Marks
open Frontier

inductive Climb : Nat → Tm → Prop where
  | zero (x) : Climb 0 x
  | step {n x y} : Climb n x → Approx x y → (¬ Sync x y) → Climb (n+1) y

variable {x y z t a b : Tm} {n : Nat}

theorem Climb.bound (h : Climb n x) : n ≤ liveSize x := by
  induction h with
  | zero => exact Nat.zero_le _
  | step _ e d ih =>
    rcases liveCompare e with lt|⟨_,p⟩
    · omega
    exact (d ⟨0,p⟩).elim

theorem Climb.support (h : Climb n x) (p : Support a x) : Climb n a := by
  induction h generalizing a with
  | zero => exact .zero _
  | @step n y x _ e d ih =>
    obtain ⟨_,q⟩ := supportExists y
    exact .step (ih q) (q.mono p e) (fun k => d (q.2.1.symm.trans (k.trans p.2.1)))

theorem Climb.above (h : Climb n x) (p : Approx x y) : Climb n y := by
  cases h with
  | zero => exact .zero _
  | step k e d =>
    exact .step k (approxTrans e p) (fun s => d (s.interval e p))

theorem Climb.plan (h : Climb n x) (ss) : Climb n (runPlan ss x) := by
  induction h with
  | zero => exact .zero _
  | step _ e d ih => exact .step ih (planApprox ss e) (fun k => d ((planSync ss e).mp k))

private theorem maximum {P : Nat → Prop} (start : P 0) (k) :
    ∃ n, P n ∧ ∀ m, P m → m ≤ k → m ≤ n := by
  induction k with
  | zero => exact ⟨_,start,fun _ _ h => h⟩
  | succ k ih =>
    by_cases p : P (k+1)
    · exact ⟨_,p,fun _ _ h => h⟩
    obtain ⟨i,q,b⟩ := ih
    exact ⟨i,q,fun m z h => b m z (by
      have ne : m ≠ k+1 := fun e => p (e ▸ z)
      omega)⟩

theorem climbMax (x) : ∃ n, Climb n x ∧ ∀ m, Climb m x → m ≤ n := by
  obtain ⟨i,p,h⟩ := maximum (P := fun n => Climb n x) (.zero x) (liveSize x)
  exact ⟨i,p,fun _ k => h _ k k.bound⟩

noncomputable def supportHeight (x : Tm) := Classical.choose (climbMax x)

theorem heightSpec (x) :
    Climb (supportHeight x) x ∧ ∀ n, Climb n x → n ≤ supportHeight x :=
  Classical.choose_spec (climbMax x)

theorem heightBound (x) : supportHeight x ≤ liveSize x := (heightSpec x).1.bound

theorem heightMono (p : Approx x y) : supportHeight x ≤ supportHeight y :=
  (heightSpec _).2 _ ((heightSpec _).1.above p)

theorem heightRed (p : Red x y) : supportHeight x ≤ supportHeight y := by
  obtain ⟨ss,rfl⟩ := redPlan p
  exact (heightSpec _).2 _ ((heightSpec _).1.plan ss)

theorem Support.height (p : Support a x) : supportHeight a = supportHeight x :=
  Nat.le_antisymm (heightMono p.1) ((heightSpec _).2 _ ((heightSpec _).1.support p))

theorem heightGain (p : Approx x y) (d : ¬ Sync x y) : supportHeight x < supportHeight y :=
  (heightSpec _).2 _ (.step (heightSpec _).1 p d)

/-- Along a structural comparison the numerical test is exact.
    Defining the height uses classical choice, not a decision procedure. -/
theorem heightCriterion (p : Approx x y) :
    supportHeight x = supportHeight y ↔ Sync x y := by
  constructor
  · intro h
    exact Classical.byContradiction fun d => (Nat.ne_of_lt (heightGain p d)) h
  intro k
  obtain ⟨a,q⟩ := supportExists y
  exact Nat.le_antisymm (heightMono p) (q.height ▸ heightMono (q.2.2 p k))

/-- Each comparison gives a bound with a fixed offset in the number
    of developments. For different H-classes each inequality is strict. -/
theorem heightShift (l : Below a b) :
    ∃ c, ∀ n, supportHeight (passes n a) ≤ supportHeight (passes (n+c) b) ∧
      (supportHeight (passes n a) = supportHeight (passes (n+c) b) → H a b) := by
  obtain ⟨x,y,p,q,e⟩ := l.directed
  obtain ⟨c,u⟩ := q.cofinal
  refine ⟨c,fun n => ?_⟩
  rw [passesSum]
  have f := passesApprox e n
  have i := heightRed (passesMono p n)
  have j := heightMono f
  have k := heightRed (passesMono u n)
  refine ⟨Nat.le_trans i (Nat.le_trans j k),fun eq => ?_⟩
  have h := ((heightCriterion f).mp (by omega)).eqH
  exact (p.trans (passesRed x n)).eqH.trans (h.trans (q.trans (passesRed y n)).eqH.symm)

/-- Every strict cycle forces two additional steps between *each*
    stage and the stage a fixed distance further on, even if one
    continues reducing the latter. -/
theorem heightRate (l : Below a b) (r : Below b a) (d : ¬ H a b) :
    ∃ c, 0 < c ∧ ∀ n w, Red (passes (n+c) a) w →
      supportHeight (passes n a) + 2 ≤ supportHeight w := by
  obtain ⟨i,u⟩ := heightShift l
  obtain ⟨j,v⟩ := heightShift r
  have h (n) : supportHeight (passes n a) + 2 ≤ supportHeight (passes (n+(i+j)) a) := by
    have p := Nat.lt_of_le_of_ne (u n).1 (fun e => d ((u n).2 e))
    have q := Nat.lt_of_le_of_ne (v (n+i)).1 (fun e => d ((v (n+i)).2 e).symm)
    rw [← Nat.add_assoc]; omega
  refine ⟨i+j,?_,fun n _ r => Nat.le_trans (h n) (heightRed r)⟩
  have k := h 0
  by_cases z : i+j = 0
  · rw [z,Nat.zero_add] at k; omega
  omega

/-- Even when the endpoints are H-equal, failing to match at every
    simultaneous stage forces a gain of at least one per block. -/
theorem syncRate (p : Approx x y) (h : H x y) (d : ¬ Sync x y) :
    ∃ c, 0 < c ∧ ∀ n, supportHeight (passes n x) < supportHeight (passes (n+c) x) := by
  obtain ⟨c,k⟩ := heightShift (.eq h.symm)
  have u (n) : supportHeight (passes n x) < supportHeight (passes (n+c) x) := by
    refine Nat.lt_of_lt_of_le (heightGain (passesApprox p n) ?_) (k n).1
    rintro ⟨m,t⟩
    exact d ⟨m+n,by rw [passesSum,passesSum]; exact t⟩
  refine ⟨c,?_,u⟩
  by_cases z : c = 0
  · subst c; exact (Nat.lt_irrefl _ (u 0)).elim
  omega

end RangeH.Marks
