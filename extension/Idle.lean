import extension.FreeRoot

/- Ignore occurrences of a free index inside unsolvable subterms.
   Substitution for this index cannot increase the application depth. -/
namespace RangeH.Marks.Clock
open Tm Frontier
namespace Rule

variable {g : Rule} {s : Env} {r : Nat → Nat} {a b x y : Tm} {m n : Nat}

theorem Free.rename (p : g.Free a x) (r : Nat → Nat) :
    g.Free (ren r a) (ren r x) := by
  cases p with
  | neu _ h =>
    apply Free.neu
    induction h with
    | var => exact .var _
    | app _ i => exact .app i
  | @hit b a d e v =>
    have h := g.subst e (fun k => Tm.v (r k))
    have w : up (fun k => Tm.v (r k)) = fun k => Tm.v (inc r k) := by
      funext k; cases k <;> rfl
    rw [w] at h
    refine .hit ?_ (d := ren (inc r) d) ?_
    · simpa only [← sub_ren,sub_id] using h
    rw [← ren_inst,v]; rfl

theorem depthRename (g : Rule) (r : Nat → Nat) (t : Tm) :
    g.depth (ren r t) ≤ g.depth t := by
  induction t generalizing r with
  | v => exact Nat.le_refl _
  | lam _ i => exact i _
  | ap f x i j =>
    rw [ren]
    by_cases s : Sol (ap (ren r f) (ren r x))
    · have t : Sol (ap f x) := Sol.pullRen (r := r) s
      have u := i r
      have w := j r
      by_cases e : g.Free f x
      · rw [depthFree s (e.rename r),depthFree t e]; omega
      rw [depthApp t e,depth,if_pos s]
      split <;> omega
    rw [depthZero _ s]; omega

inductive Idle : Nat → Tm → Prop where
  | dead {n : Nat} {t : Tm} : (¬ Sol t) → Idle n t
  | var {n i : Nat} : i ≠ n → Idle n (v i)
  | abs {n : Nat} {b : Tm} : Idle (n+1) b → Idle n (lam b)
  | app {n : Nat} {f x : Tm} : Idle n f → Idle n x → Idle n (ap f x)

theorem Idle.prune (p : Idle n y) (l : Approx x y) : Idle n x := by
  induction p generalizing x with
  | dead e => exact .dead fun s => e (l.sol s)
  | var e =>
    cases l with
    | erase u => exact .dead u
    | var => exact .var e
  | abs _ i =>
    cases l with
    | erase u => exact .dead u
    | abs h => exact .abs (i h)
  | app _ _ i j =>
    cases l with
    | erase u => exact .dead u
    | app h k => exact .app (i h) (j k)

theorem Idle.rename (p : Idle n x) (l : ∀ i, i ≠ n → r i ≠ m) : Idle m (ren r x) := by
  induction p generalizing r m with
  | dead e => exact .dead fun s => e (Sol.pullRen s)
  | var e => exact .var (l _ e)
  | app _ _ i j => exact .app (i l) (j l)
  | abs _ i =>
    apply Idle.abs
    apply i
    intro k e
    cases k with
    | zero => exact Nat.zero_ne_add_one _
    | succ => exact (Nat.succ_ne_succ_iff.mpr (l _ (Nat.succ_ne_succ_iff.mp e)))

theorem Idle.wk (p : Idle n x) : Idle (n+1) (RangeH.wk x) :=
  p.rename fun _ e => Nat.succ_ne_succ_iff.mpr e

theorem Idle.unused (x : Tm) : Idle 0 (RangeH.wk x) := by
  have aux (t : Tm) {r : Nat → Nat} {m} (h : ∀ i, r i ≠ m) : Idle m (ren r t) := by
    induction t generalizing r m with
    | v => exact .var (h _)
    | ap _ _ i j => exact .app (i h) (j h)
    | lam _ i =>
      apply Idle.abs
      apply i
      intro k
      cases k with
      | zero => exact Nat.zero_ne_add_one _
      | succ => exact Nat.succ_ne_succ_iff.mpr (h _)
  exact aux _ (fun _ => Nat.succ_ne_zero _)

theorem Idle.upEnv (l : ∀ i, i ≠ n → Idle m (s i)) :
    ∀ i, i ≠ n+1 → Idle (m+1) (up s i)
  | 0, _ => .var (Nat.zero_ne_add_one _)
  | i+1, e => (l i (Nat.succ_ne_succ_iff.mp e)).wk

theorem Idle.subst (p : Idle n x) (l : ∀ i, i ≠ n → Idle m (s i)) :
    Idle m (sub s x) := by
  induction p generalizing s m with
  | dead e => exact .dead fun a => e (Sol.pull a)
  | var e => exact l _ e
  | app _ _ i j => exact .app (i l) (j l)
  | abs _ i => exact .abs (i (Idle.upEnv l))

theorem Idle.body (p : Idle n (lam b)) : Idle (n+1) b := by
  cases p with
  | dead e => exact .dead fun s => e (.under s)
  | abs p => exact p

theorem Idle.plug (p : Idle (n+1) b) (l : Idle n x) : Idle n (inst b x) := by
  apply p.subst
  intro i e
  cases i with
  | zero => exact l
  | succ => exact .var (Nat.succ_ne_succ_iff.mp e)

theorem Idle.step (p : Idle n x) (l : Par x y) : Idle n y := by
  induction l generalizing n with
  | var => exact p
  | lam _ i => exact .abs (i p.body)
  | ap a b i j =>
    cases p with
    | dead e => exact .dead fun s => e (s.back (a.red.ap b.red))
    | app l r => exact .app (i l) (j r)
  | beta a b i j =>
    cases p with
    | dead e => exact .dead fun s => e (s.back (Par.beta a b).red)
    | app l r => exact (i l.body).plug (j r)

/-- If every other variable is simply renamed, the live structure is
    unchanged by substituting for an idle variable, up to renaming. -/
theorem Idle.change (p : Idle n x) (r : Nat → Nat) (l : ∀ i, i ≠ n → s i = v (r i)) :
    Twin (sub s x) (ren r x) := by
  induction p generalizing s r with
  | dead e => exact .erase (fun d => e (Sol.pull d)) (fun _ d => e (Sol.pullRen d))
  | var e => rw [sub,ren,l _ e]; exact .var _
  | app _ _ i j => exact .app (i r l) (j r l)
  | abs _ i =>
    apply Shape.abs
    apply i
    intro k e
    cases k with
    | zero => rfl
    | succ k =>
      change RangeH.wk (s k) = _
      rw [l _ (Nat.succ_ne_succ_iff.mp e)]; rfl

end Rule

end RangeH.Marks.Clock
