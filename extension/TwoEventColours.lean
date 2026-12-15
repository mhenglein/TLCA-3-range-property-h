import extension.TwoEventValue
import extension.TwoEventReplay

/- Count only changes between the two original H-classes.
   All terms in a chain are prunings of one finite open term. -/
namespace RangeH.Marks.Clock.TwoEvent.Absorb
open Tm Frontier FixedOperator

variable {x y z a b t u d m l r f g : Tm} {s q : Env} {n : Nat}

inductive Chain (a b : Tm) (s : Env) : Nat → Tm → Prop where
  | start {t : Tm} : H (sub s t) a → Chain a b s 0 t
  | pair {u m t : Tm} {n : Nat} : Chain a b s n u → Approx u m → H (sub s m) b →
      Approx m t → H (sub s t) a → Chain a b s (n+1) t

theorem Chain.top (h : Chain a b s n t) : H (sub s t) a := by
  cases h <;> assumption

theorem Chain.move (h : Chain a b s n t) (p : Move s t q u) : Chain a b q n u := by
  induction h generalizing u with
  | start k => exact .start (p.eq.symm.trans k)
  | pair _ e i g c k =>
    obtain ⟨_,w,j⟩ := p.down g
    obtain ⟨_,x,o⟩ := w.down e
    exact .pair (k x) o (w.eq.symm.trans i) j (p.eq.symm.trans c)

theorem Chain.bound (h : Chain a b s n t) (k : ¬ H a b) : 2*n ≤ liveSize t := by
  induction h with
  | start => exact Nat.zero_le _
  | pair h i l j r e =>
    rcases liveCompare i with x|⟨_,w⟩
    · rcases liveCompare j with y|⟨_,v⟩
      · omega
      exact (k (r.symm.trans ((v.eqH.symm.uniform _).trans l))).elim
    exact (k (h.top.symm.trans ((w.eqH.uniform _).trans l))).elim

theorem peak (h : H (sub s t) a) (k : ¬ H a b) :
    ∃ n, Chain a b s n t ∧ ∀ j, Chain a b s j t → j ≤ n := by
  have aux (r : Nat) : ∃ n, Chain a b s n t ∧ ∀ j, Chain a b s j t → j ≤ r → j ≤ n := by
    induction r with
    | zero => exact ⟨_,.start h,fun _ _ e => e⟩
    | succ r i =>
      by_cases v : Chain a b s (r+1) t
      · exact ⟨_,v,fun _ _ e => e⟩
      obtain ⟨n,j,e⟩ := i
      exact ⟨_,j,fun m x y => e _ x (by
        have d : m ≠ r+1 := fun f => v (f ▸ x)
        omega)⟩
  obtain ⟨_,p,u⟩ := aux (liveSize t)
  exact ⟨_,p,fun _ v => u _ v (by have := v.bound k; omega)⟩

def localAt : Context → Env → Env
  | .hole, s => s
  | .abs c, s => localAt c (up s)
  | .left c _, s | .right _ c, s => localAt c s

theorem around (c : Context) (h : Move (localAt c s) x (localAt c s) y) :
    Move s (c.atTerm x) s (c.atTerm y) := by
  induction c generalizing s with
  | hole => exact h
  | abs _ i => exact .abs (i h)
  | left _ _ i => exact .app (i h) (.carry (.red (.refl _)))
  | right _ _ i => exact .app (.carry (.red (.refl _))) (i h)

/-- Both copies of the first class and the intervening second class
    occur in the result of this contraction in its original context. -/
def Jump (a b : Tm) (s : Env) (n : Nat) (p : Contraction) :=
  (¬ Chain a b s (n+1) p.start) ∧ Chain a b s (n+1) p.finish

def Split (s : Env) (x : Tm) :=
  ∃ t, Approx t x ∧ Sol (sub s t) ∧ ¬ H (sub s t) (sub s x)

theorem split (h : ¬ Atom s x) : Split s x := by
  apply Classical.byContradiction
  intro d
  exact h (fun _ e l => Classical.byContradiction fun w => d ⟨_,e,l,w⟩)

theorem irreversibility {p : Contraction} (w : ¬ Move s p.finish s p.start) :
    2 ≤ uses 0 p.body ∧ Split (localAt p.ctx s) p.arg ∧
    Split (localAt p.ctx s) (inst p.body p.arg) ∧ Split s p.finish ∧
    ¬ Move s p.finish s p.start := by
  have d : ¬ Reversible (localAt p.ctx s) (ap (lam p.body) p.arg) (inst p.body p.arg) :=
    fun t => w (around p.ctx t)
  refine ⟨Nat.lt_of_not_ge (fun t => d (crossing _ _ _ (.inl t))),
    split (fun e => d (crossing _ _ _ (.inr e))),split ?_,split ?_,w⟩
  · exact fun e => d (.atom e ((H.beta _ _).symm.uniform _))
  exact fun e => w (.atom e (p.red.eqH.symm.uniform _))

theorem Jump.conflict {p} (h : Jump a b s n p) :
    2 ≤ uses 0 p.body ∧ Split (localAt p.ctx s) p.arg ∧
    Split (localAt p.ctx s) (inst p.body p.arg) ∧ Split s p.finish ∧
    ¬ Move s p.finish s p.start :=
  irreversibility fun e => h.1 (h.2.move e)

variable {ps : List Contraction}

theorem first (p : Serial x ps y) (l : ¬ Chain a b s (n+1) x) (j : Chain a b s (n+1) y) :
    ∃ c ∈ ps, Jump a b s n c := by
  induction p with
  | nil => exact (l j).elim
  | cons c _ i =>
    by_cases k : Chain a b s (n+1) c.finish
    · exact ⟨_,List.mem_cons_self,l,k⟩
    obtain ⟨_,v,w⟩ := i k j
    exact ⟨_,List.mem_cons_of_mem _ v,w⟩

/-- Use the maximum on the result of the lower reduction, whatever
    that reduction does. The threshold works for every upper list. -/
theorem onset (p : Move s y s x) (i : Approx x m) (j : Approx m t)
    (g : H (sub s x) a) (r : H (sub s m) b) (e : H (sub s t) a) (d : ¬ H a b) :
    ∃ n, Chain a b s n x ∧ (∀ k, Chain a b s k x → k ≤ n) ∧
      ∀ ps, Serial y ps t → ∃ c ∈ ps, Jump a b s n c := by
  obtain ⟨n,w,v⟩ := peak g d
  exact ⟨n,w,v,fun _ u => first u (fun h => Nat.not_succ_le_self _ (v _ (h.move p)))
    (.pair w i r j e)⟩

end RangeH.Marks.Clock.TwoEvent.Absorb
