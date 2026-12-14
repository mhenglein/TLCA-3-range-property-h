import extension.LongColumn

/- Store any term under one unused binder. Repacking this input
   introduces beta redexes only. The identity reads the term back. -/
namespace RangeH.Marks.Clock.RepackedRows
open Tm Frontier

def boxIn (x : Tm) := lam (wk x)
def inputRow (n) (x : Tm) := ap (iter n) (boxIn x)
def point (n) (x : Tm) (i : Nat) := ap (iter (n-i)) (trail i (boxIn x))

theorem boxRed {x y} (p : Red x y) : Red (boxIn x) (boxIn y) :=
  (p.mapRen Nat.succ).lam

theorem boxApprox {x y} (p : Approx x y) : Approx (boxIn x) (boxIn y) :=
  .abs (p.mapRen Nat.succ)

theorem trailDrop (x i) : Red (trail (i+1) (boxIn x)) (trail i (boxIn x)) := by
  cases i with
  | zero => exact Wrap.openFn (wk x)
  | succ i => exact Wrap.openFn (ap (wk (trail i (boxIn x))) (v 0))

private theorem readBox (x) : Red (ap (boxIn x) first) x := by
  have p := Red.beta (wk x) first
  rwa [inst_wk] at p

theorem boxSol {x} (p : Sol x) : Sol (ap (boxIn x) first) :=
  p.back (readBox x)

private theorem inputOpen (n x) :
    Red (inputRow n x) (lam (ap (v 0) (ap (wk (boxIn x)) first))) :=
  (iterRed n).apL.trans (.beta _ _)

theorem decode (n x) : Red (ap (inputRow n x) ident) x := by
  have p := Red.beta (ap (v 0) (ap (wk (boxIn x)) first)) ident
  change Red _ (ap ident (ap (inst (wk (boxIn x)) ident) first)) at p
  rw [inst_wk] at p
  exact (inputOpen n x).apL.trans (p.trans ((Red.beta (v 0) _).trans (readBox x)))

theorem inputLive (n x) : Sol (inputRow n x) :=
  Sol.back (.under (.app (.var _ _))) (inputOpen n x)

theorem inputClosed (n) {x} (p : Closed x) : Closed (inputRow n x) :=
  ⟨iterClosed n,p.mapRen (fun _ d => by omega)⟩

end RangeH.Marks.Clock.RepackedRows
