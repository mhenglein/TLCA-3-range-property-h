import extension.MarkStep

/- Construct both the runtime action and its code as genuine lambda programs.
   The controller must update the actual payload and the quoted tape alike. -/
namespace RangeH.Marks
open Tm Guard Code Frontier

theorem waitProg :
    C (fun x : Tm × Nat => box x.1 (num x.2)) (fun x => waitFor x.2 x.1) := by
  apply natProgram id (fun t n => waitFor n t)
  · exact ⟨lam (lam (ap (v 0) (v 1))),by simp [Closed,Bdd],fun i => Red.beta _ _⟩
  intro I u t n ht _ ih
  refine ((C.lit (pickClosed false)).app (ih t ht)).post ?_
  intro i
  exact Red.beta _ _

theorem waitCode :
    C (fun x : Tm × Nat => box (tm x.1) (num x.2)) (fun x => tm (waitFor x.2 x.1)) := by
  apply natProgram tm (fun t n => tm (waitFor n t))
  · exact ((C.lit (tmClosed (v 0))).node liftProg).abs
  intro I u t n ht _ ih
  exact (liftProg.pull _ (ih t ht)).abs

/-- Abstract over a fresh variable in the output. -/
theorem bindProg {A : Type} {u : A → Tm} {b : A × Tm → Tm}
    (lift : A → A) (w : ∀ i, u (lift i) = wk (u i))
    (c : C (fun i : A × Tm => box (u i.1) i.2) b) :
    C u (fun i => lam (b (lift i,v 0))) := by
  obtain ⟨p,h,r⟩ := c
  refine ⟨lam (lam (ap p (box (v 1) (v 0)))),?_,?_⟩
  · exact ⟨embed h 2,boxBdd (a := v 1) (b := v 0) (by simp [Bdd]) (by simp [Bdd])⟩
  intro i
  refine (Red.beta _ _).trans ?_
  unfold inst
  rw [sub,sub,h.fixed,boxSub]
  apply Red.lam
  have e := r (lift i,v 0)
  dsimp only at e
  rw [w] at e
  exact e

def args (p : Nat × Tm) := box (num p.1) p.2
def raise (p : Nat × Tm) := (p.1,wk p.2)

theorem raiseArgs (i) : args (raise i) = wk (args i) := by
  unfold args raise
  dsimp only
  change box (num i.1) (wk i.2) = wk (box (num i.1) i.2)
  unfold box
  rw [wk,ren,ren,ren]
  simp only [ren_wk,ren]
  simp only [wk,(numClosed _).weak]
  rfl

theorem gateProg : C args (fun i => lam (waitFor i.1 (ap (wk i.2) (v 0)))) := by
  let b := fun i : (Nat × Tm) × Tm => waitFor i.1.1 (ap i.1.2 i.2)
  apply bindProg (b := b) raise raiseArgs
  have p := C.arg (fun i : (Nat × Tm) × Tm => box (box (num i.1.1) i.1.2) i.2)
  exact waitProg.pull (fun i : (Nat × Tm) × Tm => (ap i.1.2 i.2,i.1.1)) ((p.fst.snd.app p.snd).duo p.fst.fst)

theorem stageProg : C args (fun i => stageOne i.1 i.2) := by
  let b := fun i : (Nat × Tm) × Tm =>
    feed i.1.1 (ap i.1.2 (lam (waitFor i.1.1 (ap (wk i.2) (v 0)))))
  apply bindProg (b := b) raise raiseArgs
  have p := C.arg (fun i : (Nat × Tm) × Tm => box (box (num i.1.1) i.1.2) i.2)
  have g := gateProg.pull (fun i : (Nat × Tm) × Tm => (i.1.1,i.2)) (p.fst.fst.duo p.snd)
  exact ((manyProg co).pull (fun i : (Nat × Tm) × Tm =>
    (ap i.1.2 (lam (waitFor i.1.1 (ap (wk i.2) (v 0)))),i.1.1))
    ((p.fst.snd.app g).duo p.fst.fst)).app (C.lit ci)

theorem runProbe : C (fun i : Nat × Tm => box (num i.1) i.2) (fun i => probe i.1 i.2) := by
  have p := C.arg (fun i : Nat × Tm => box (num i.1) i.2)
  have a := stageProg.pull (fun i : Nat × Tm => (i.1+1,i.2)) (p.fst.succ.duo p.snd)
  exact stageProg.pull (fun i : Nat × Tm => (i.1+1,stageOne (i.1+1) i.2)) (p.fst.succ.duo a)

variable {J : Type} {u x : J → Tm} {n : J → Nat}

theorem quoteStage (h : C u (fun i => num (n i))) (g : C u (fun i => tm (x i))) :
    C u (fun i => tm (stageOne (n i) (x i))) := by
  have d := (waitCode.pull (fun i => (ap (v 1) (v 0),n i))
    ((C.lit (tmClosed (ap (v 1) (v 0)))).duo h)).abs
  have a := (liftProg.pull x g).node d
  exact (((manyCode bot).pull (fun i => (ap (wk (x i)) (gate (n i)),n i)) (a.duo h)).node
    (C.lit (tmClosed ident))).abs

theorem quoteProbe (h : C u (fun i => num (n i))) (g : C u (fun i => tm (x i))) :
    C u (fun i => tm (probe (n i) (x i))) :=
  quoteStage h.succ (quoteStage h.succ g)

end RangeH.Marks
