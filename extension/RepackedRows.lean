import extension.PurePadded

/- Repack the argument as a lambda at every forwarding step.
   The pack around a bare variable does not reduce to that variable. -/
namespace RangeH.Marks.Clock.RepackedRows
open Tm Frontier

def first := lam (lam (v 1))
def base := lam (lam (ap (v 0) (ap (v 1) first)))
def pack (x : Tm) := lam (ap (wk x) (v 0))
def wrap (f : Tm) := lam (ap (wk f) (pack (v 0)))

def iter : Nat → Tm
  | 0 => base
  | n+1 => wrap (iter n)

def trail : Nat → Tm → Tm
  | 0, t => t
  | n+1, t => pack (trail n t)

def seed := lam (lam (lam (ap (ap (v 0) ident)
  (ap (v 1) (ap (ap (v 2) (v 2)) (wrap (v 1)))))))
def start (x : Tm) := ap (ap seed seed) x
def opened (x : Tm) := lam (ap (ap (v 0) ident) (ap (wk x) (start (wrap (wk x)))))
def frame := lam (opened (v 0))
def call (n) := start (iter n)
def row (n) := ap (iter n) (call (n+1))
def entry (n i) := ap (iter (n-i)) (trail i (call (n+1)))
def result (n) := lam (ap (v 0) (ap (wk (trail n (call (n+1)))) first))

variable {x : Tm} {i n m : Nat}

theorem wrapRen (r f) : ren r (wrap f) = wrap (ren r f) := by
  simp only [wrap,ren,ren_wk]
  rfl

theorem wrapSub (s f) : sub s (wrap f) = wrap (sub s f) := by
  simp only [wrap,sub,sub_wk]
  rfl

theorem wrapTurn (f x) : Turn (ap (wrap f) x) (ap f (pack x)) := by
  have h := Turn.beta (ap (wk f) (Wrap.eta (v 0))) x
  unfold inst at h
  rw [sub,← inst,inst_wk,Wrap.etaSub] at h
  exact h

theorem iterClosed (n) : Closed (iter n) := by
  induction n with
  | zero => simp [Closed,Bdd,iter,base,first]
  | succ n h =>
    exact ⟨h.mapRen (fun _ d => by omega),Wrap.etaBdd (x := v 0) (Nat.zero_lt_succ _)⟩

theorem seedClosed : Closed seed := by simp [Closed,Bdd,seed,wrap,pack,ident,wk,ren]

theorem callClosed (n) : Closed (call n) := ⟨⟨seedClosed,seedClosed⟩,iterClosed n⟩

theorem trailClosed (n i) : Closed (trail i (call n)) := by
  induction i with
  | zero => exact callClosed n
  | succ i h => exact Wrap.etaBdd h

theorem iterRed (n) : Red (iter n) base := by
  induction n with
  | zero => exact .refl _
  | succ n h =>
    have cut : Red (ap (wk base) (pack (v 0)))
        (lam (ap (v 0) (ap (pack (v 1)) first))) := .beta _ _
    have use : Red (ap (pack (v 1)) first) (ap (v 1) first) := .beta _ _
    exact ((h.mapRen Nat.succ).apL.trans (cut.trans use.apR.lam)).lam

theorem trailFront (n x) : trail n (pack x) = trail (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg pack ih

theorem dispatch : Turn (ap seed seed) frame := .beta _ _

theorem beginRun (x) : Turn (start x) (opened x) := by
  have e := Turn.beta (opened (v 0)) x
  have z : inst (opened (v 0)) x = opened x := by
    simp only [inst,opened,start,sub,wrapSub,sub_wk]
    rfl
  rw [z] at e
  exact .more dispatch e

theorem opens (n) : Turn (call n) (lam (ap (ap (v 0) ident) (row n))) := by
  have e := beginRun (iter n)
  rw [opened,show wk (iter n) = iter n from (iterClosed n).weak _] at e
  exact e

/- The recursive call exposes a lambda, so every pack of it has
   the same beta reduct. This argument does not apply to a variable. -/
theorem trailOpen (n i) : Red (trail i (call n)) (lam (ap (ap (v 0) ident) (row n))) := by
  induction i with
  | zero => exact (opens n).red
  | succ i h => exact (h.mapRen Nat.succ).apL.lam.trans (Wrap.openFn _)

theorem trailH (n i) : H (trail i (call n)) (call n) :=
  (trailOpen n i).eqH.trans (opens n).red.eqH.symm

theorem live (n) : Sol (call n) :=
  Sol.back (.under (.app (.app (.var _ _)))) (opens n).red

theorem peel (l : i ≤ n) (x) : Turns i (ap (iter n) x) (ap (iter (n-i)) (trail i x)) := by
  induction i generalizing x n with
  | zero => exact .nil _
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_sub_succ,← trailFront]
      exact .next (wrapTurn ..) (ih (by omega) _)

theorem finish (n) : Complete (n+1) (row n) (result n) := by
  have h := peel (Nat.le_refl n) (call (n+1))
  rw [Nat.sub_self] at h
  have z : Turn (ap (iter 0) (trail n (call (n+1)))) (result n) := .beta _ _
  have t := Iteration.thenTurns h (Turns.next z (.nil _))
  rw [Nat.add_comm 1 n] at t
  exact ⟨t,fun _ u => by cases u⟩

theorem rowLive (n) : Sol (row n) :=
  Sol.back (.under (.app (.var _ _))) (finish n).1.red

theorem tail (h : Inside x (result n)) : Inside x (call (n+1)) := by
  have drop (i) : Inside x (wk (trail i (call (n+1)))) → Inside x (call (n+1)) := by
    induction i with
    | zero =>
      rw [trail,show wk (call (n+1)) = call (n+1) from (callClosed _).weak _]
      exact id
    | succ i ih =>
      rw [show wk (trail (i+1) (call (n+1))) = trail (i+1) (call (n+1))
        from (trailClosed _ _).weak _]
      exact fun w => ih w.under.left
  exact drop n h.under.right.left

theorem visit (h : Inside x (row n)) (l : n ≤ m) : Inside x (row m) := by
  induction l with
  | refl => exact h
  | step _ ih => exact ((tail ((finish _).1.inside ih)).next (opens _)).under.right

theorem enters (n) : Inside (call 0) (row n) :=
  visit ((Inside.refl _).next (opens 0)).under.right (Nat.zero_le n)

end RangeH.Marks.Clock.RepackedRows
