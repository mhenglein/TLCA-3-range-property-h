import RangeH.Recursion
/- β development on quoted terms, including capture-avoiding substitution. -/
namespace RangeH.Code
open Tm Guard

def shift : Nat → Nat → Nat
  | 0 => Nat.succ
  | k+1 => inc (shift k)

def replace (x : Tm) : Nat → Env
  | 0 => push x v
  | k+1 => up (replace x k)

theorem predProg : C num (fun i => num i.pred) := by
  apply C.byNat (n := id) (C.arg num)
  · intro J k h
    simp only [id_eq] at h
    simp only [h]; exact C.lit (numClosed 0)
  · intro J k m h g
    simp only [id_eq] at h
    simp only [h,Nat.pred_succ] at g ⊢; exact g

theorem shiftProg : C (fun a : Nat × Nat => box (num a.1) (num a.2))
    (fun a => num (shift a.2 a.1)) := by
  apply natProgram num (fun i k => num (shift k i))
  · exact (C.arg num).succ
  intro I u i k hi _ ih
  have pred := ih (fun a => (i a).pred) (predProg.pull i hi)
  apply hi.byNat
  · intro J r h; simp only [h]; exact C.lit (numClosed 0)
  · intro J r m h _
    have j := pred.change r
    simp only [h,Nat.pred_succ] at j
    simp only [h]
    exact j.succ

theorem renProg : C (fun a : Nat × Tm => box (num a.1) (tm a.2))
    (fun a => tm (ren (shift a.1) a.2)) := by
  apply termProgram num (fun k t => tm (ren (shift k) t))
  · intro I u k n ck cn
    exact (shiftProg.pull (fun i => (n i,k i)) (cn.duo ck)).vr
  · intro I u k b ck _ ih
    exact (ih (fun i => k i + 1) ck.succ).abs
  · intro I u k b c _ _ _ h g
    exact h.node g

theorem liftProg : C tm (fun x => tm (wk x)) :=
  renProg.pull (fun t => (0,t)) ((C.lit (numClosed 0)).duo (C.arg tm))

def pc (a : Tm × Nat) := box (tm a.1) (num a.2)

theorem replaceProg : C (fun a : (Tm × Nat) × Nat => box (pc a.1) (num a.2))
    (fun a => tm (replace a.1.1 a.2 a.1.2)) := by
  apply natProgram pc (fun a k => tm (replace a.1 k a.2))
  · have h : C pc (fun a => box (tm a.1) (num a.2)) := C.arg pc
    apply h.snd.byNat
    · intro J r e; simp only [e]; exact h.fst.change r
    · intro J r m e g; simp only [e]; exact g.vr
  intro I u a k ca _ ih
  have cp : C u (fun i => box (tm (a i).1) (num (a i).2)) := ca
  let d := fun i => ((a i).1,(a i).2.pred)
  have pp := ih d (cp.fst.duo (predProg.pull _ cp.snd))
  apply cp.snd.byNat
  · intro J r e; simp only [e]; exact C.lit (tmClosed (v 0))
  · intro J r m e _
    have h := pp.change r
    simp only [d,e,Nat.pred_succ] at h
    simp only [e]
    exact liftProg.pull _ h

theorem subProg : C (fun a : (Tm × Nat) × Tm => box (pc a.1) (tm a.2))
    (fun a => tm (sub (replace a.1.1 a.1.2) a.2)) := by
  apply termProgram pc (fun a t => tm (sub (replace a.1 a.2) t))
  · intro I u a n ca cn
    have cp : C u (fun i => box (tm (a i).1) (num (a i).2)) := ca
    exact replaceProg.pull (fun i => (((a i).1,n i),(a i).2)) ((cp.fst.duo cn).duo cp.snd)
  · intro I u a b ca _ ih
    have cp : C u (fun i => box (tm (a i).1) (num (a i).2)) := ca
    exact (ih (fun i => ((a i).1,(a i).2+1)) (cp.fst.duo cp.snd.succ)).abs
  · intro I u a b c _ _ _ h g; exact h.node g

theorem instProg : C (fun a : Tm × Tm => box (tm a.1) (tm a.2))
    (fun a => tm (inst a.1 a.2)) := by
  have p := C.arg (fun a : Tm × Tm => box (tm a.1) (tm a.2))
  exact subProg.pull (fun (a : Tm × Tm) => ((a.2,0),a.1)) ((p.snd.duo (C.lit (numClosed 0))).duo p.fst)

theorem passProg : C tm (fun x => tm (pass x)) := by
  apply simpleTm
  · intro I u n cn; exact cn.vr
  · intro I u b _ g; exact g.abs
  intro I u b c hb _ h g
  apply hb.byTerm
  · intro J k n e _
    have a := h.change k
    simp only [e] at a ⊢
    exact a.node (g.change k)
  · intro J k t e _
    have a := h.change k
    simp only [e] at a ⊢
    have v : C (fun j => u (k j)) (fun j => tm (pass (t j))) := by
      refine ((a.app (C.lit (pickClosed true))).app (C.lit (pickClosed true))).post ?_
      intro j
      exact ((projR _ _).ap (.refl _)).trans (projR _ _)
    exact instProg.pull (fun j => (pass (t j),pass (c (k j)))) (v.duo (g.change k))
  · intro J k d p e _ _
    have a := h.change k
    simp only [e] at a ⊢
    exact a.node (g.change k)

end RangeH.Code
