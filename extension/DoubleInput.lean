import extension.AdjacentGap

/- Reuse the same normal operator every two events. The intervening
   lambda passes its argument to the recursive arm. -/
namespace RangeH.Marks.Clock.DoubleRows
open Tm Frontier FixedOperator

def arm : Nat → Tm → Tm
  | 0,x => lam (lam (ap (v 0) (ap (v 1) (wk (wk x)))))
  | n+1,x => lam (ap D (arm n (ap (v 0) (wk x))))

def call (n) (x : Tm) := ap D (arm n x)

theorem armSub (n x s) : sub s (arm n x) = arm n (sub s x) := by
  induction n generalizing x s with
  | zero => simp only [arm,sub,sub_wk]; rfl
  | succ n ih =>
    simp only [arm,sub,closed.fixed,ih,sub_wk]
    rfl

theorem step (n x) : Turns 2 (call (n+1) x) (call n (ap ident x)) := by
  have h := Turn.beta (ap D (arm n (ap (v 0) (wk x)))) ident
  unfold inst at h
  have w : sub (push ident v) (wk x) = x := inst_wk _ _
  rw [sub,closed.fixed,armSub,sub,w] at h
  exact .next (.beta _ _) (.next h (.nil _))

private theorem openZero (x) : Red (call 0 x) (lam (ap (v 0) (wk x))) := by
  have p := Red.beta (lam (ap (v 0) (ap (v 1) (wk (wk x))))) ident
  change Red _ (lam (ap (v 0) (ap ident (sub (up (push ident v)) (wk (wk x)))))) at p
  rw [sub_wk,← inst,inst_wk] at p
  exact (Red.beta (ap (v 0) ident) (arm 0 x)).trans (p.trans (Red.beta (v 0) (wk x)).apR.lam)

theorem shrink (n x) : Red (arm n x) (arm 0 x) := by
  induction n generalizing x with
  | zero => exact .refl _
  | succ n ih =>
    exact ((ih (ap (v 0) (wk x))).apR.trans (openZero _)).lam

theorem decode (n x) : Red (ap (call n x) ident) x := by
  have p := Red.beta (ap (v 0) (wk x)) ident
  change Red _ (ap ident (inst (wk x) ident)) at p
  rw [inst_wk] at p
  exact ((shrink n x).apR.trans (openZero x)).apL.trans (p.trans (.beta _ _))

theorem live (n x) : Sol (call n x) :=
  Sol.back (.under (.app (.var _ _))) ((shrink n x).apR.trans (openZero x))

private theorem armBdd (n) {x k} (h : Bdd k x) : Bdd k (arm n x) := by
  have shift {u m} (p : Bdd m u) : Bdd (m+1) (wk u) :=
    p.mapRen (fun _ e => Nat.succ_lt_succ e)
  induction n generalizing x k with
  | zero =>
    exact ⟨Nat.zero_lt_succ _,Nat.succ_lt_succ (Nat.zero_lt_succ _),shift (shift h)⟩
  | succ n ih =>
    have d : Bdd (k+1) D := by simp [Bdd,D,ident]
    exact ⟨d,ih (x := ap (v 0) (wk x)) ⟨Nat.zero_lt_succ _,shift h⟩⟩

theorem armClosed (n) {x} (h : Closed x) : Closed (arm n x) :=
  armBdd n h

end RangeH.Marks.Clock.DoubleRows
