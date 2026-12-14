import extension.ForwardTransfer
import extension.EtaRowsLimit

/- Replace each forwarding step F b by F (I b). The pre-event
   applications still agree componentwise in H. The fresh argument
   now acquires one identity application at every step. -/
namespace RangeH.Marks.Clock.PaddedRows
open Tm Frontier
open EtaRows (V)

def wrap (f : Tm) := lam (ap (wk f) (ap ident (v 0)))

def iter : Nat → Tm
  | 0 => V
  | n+1 => wrap (iter n)

def trail : Nat → Tm → Tm
  | 0, t => t
  | n+1, t => ap ident (trail n t)

def seed := lam (lam (lam (ap (ap (v 0) ident)
  (ap (v 1) (ap (ap (v 2) (v 2)) (wrap (v 1)))))))
def start (x : Tm) := ap (ap seed seed) x
def opened (x : Tm) := lam (ap (ap (v 0) ident) (ap (wk x) (start (wrap (wk x)))))
def frame := lam (opened (v 0))
def call (n) := start (iter n)
def row (n) := ap (iter n) (call (n+1))
def entry (n i) := ap (iter (n-i)) (trail i (call (n+1)))
def result (n) := lam (ap (v 0) (wk (trail n (call (n+1)))))

variable {x : Tm} {i n m : Nat}

theorem wrapRen (r f) : ren r (wrap f) = wrap (ren r f) := by
  simp only [wrap,ren,ren_wk]
  rfl

theorem wrapSub (s f) : sub s (wrap f) = wrap (sub s f) := by
  simp only [wrap,sub,sub_wk]
  rfl

theorem wrapTurn (f x) : Turn (ap (wrap f) x) (ap f (ap ident x)) := by
  have h := Turn.beta (ap (wk f) (ap ident (v 0))) x
  unfold inst at h
  rw [sub,← inst,inst_wk] at h
  exact h

theorem iterClosed (n) : Closed (iter n) := by
  induction n with
  | zero => exact EtaRows.iterClosed 0
  | succ n h =>
    exact ⟨h.mapRen (fun _ d => by omega),Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩

theorem seedClosed : Closed seed := by simp [Closed,Bdd,seed,wrap,ident,wk,ren]

theorem callClosed (n) : Closed (call n) := ⟨⟨seedClosed,seedClosed⟩,iterClosed n⟩

theorem wrapRed (f) : Red (wrap f) (Wrap.eta f) := (Red.beta (v 0) (v 0)).apR.lam

theorem iterRed (n) : Red (iter n) V := by
  induction n with
  | zero => exact .refl _
  | succ n h =>
    exact (wrapRed _).trans
      ((h.mapRen Nat.succ).apL.lam.trans (Wrap.openFn _))

theorem seedRed : Red seed EtaRows.seed := (wrapRed (v 1)).apR.apR.apR.lam.lam.lam

theorem callRed (n) : Red (call n) (EtaRows.call 0) :=
  (seedRed.ap seedRed).ap (iterRed n)

theorem noTie (n) : ¬ Tied (call n) := fun h => EtaRows.noTie (h.congr (callRed n).eqH)

theorem trailFront (n x) : trail n (ap ident x) = trail (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (ap ident) ih

theorem trailRed (n x) : Red (trail n x) x := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (Red.beta (v 0) _).trans ih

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
    | succ i ih => exact fun w => ih w.right
  exact drop n h.under.right

theorem visit (h : Inside x (row n)) (l : n ≤ m) : Inside x (row m) := by
  induction l with
  | refl => exact h
  | step _ ih => exact ((tail ((finish _).1.inside ih)).next (opens _)).under.right

theorem enters (n) : Inside (call 0) (row n) :=
  visit ((Inside.refl _).next (opens 0)).under.right (Nat.zero_le n)

end RangeH.Marks.Clock.PaddedRows
