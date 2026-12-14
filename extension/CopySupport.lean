import extension.Mixed
import extension.Plans

/- In the mixed test the source before duplication and the offending
   pruning can both be taken equal to their own supports. -/
namespace RangeH.Marks
open Tm Guard Frontier Code

variable {f : Tm → Tm} {a b t x y u : Tm}

private theorem boxSplit (p : Approx (box x y) (box a b)) : Approx x a ∧ Approx y b := by
  have drop {x y} (h : Approx (wk x) (wk y)) : Approx x y := by
    have k := h.mapRen Nat.pred
    simpa only [wk,ren_ren,show (fun i => (i+1).pred) = id from rfl,ren_id] using k
  cases p with
  | erase h _ => exact (h (.under (.app (.app (.var _ _))))).elim
  | abs h =>
    cases h with
    | erase u _ => exact (u (.app (.app (.var _ _)))).elim
    | app h r =>
      cases h with
      | erase u _ => exact (u (.app (.var _ _))).elim
      | app _ l => exact ⟨drop l,drop r⟩

private theorem slotReflect (s : Slot f) (p : Approx (f a) (f b)) :
    Approx a b ∨ Approx (f a) (f bot) := by
  induction s with
  | hole => exact .inl p
  | abs _ ih =>
    cases p with
    | erase h _ => exact .inr (.erase h (by simp))
    | abs p => exact (ih p).imp id Shape.abs
  | left _ _ ih =>
    cases p with
    | erase h _ => exact .inr (.erase h (by simp))
    | app p q => exact (ih p).imp id (fun h => .app h q)
  | right _ _ ih =>
    cases p with
    | erase h _ => exact .inr (.erase h (by simp))
    | app p q => exact (ih q).imp id (fun h => .app p h)

theorem Slot.sync (s : Slot f) (e : Approx a b) (h : Sync a b) : Sync (f a) (f b) := by
  induction s with
  | hole => exact h
  | abs k ih => exact ih.abs (k.approx e)
  | left k _ ih => exact ih.app (k.approx e) (.refl _) (.refl _ _)
  | right _ k ih => exact (Sync.refl _).app (.refl _ _) ih (k.approx e)

theorem Support.hole (s : Slot f) (p : Support (f a) (f a)) (h : ¬ Approx (f a) (f bot)) :
    Support a a := by
  refine ⟨.refl _ _,.refl _,?_⟩
  intro u e k
  exact (slotReflect s (p.2.2 (s.approx e) (s.sync e k))).resolve_right h

private theorem boxSync (e : Approx x a) (k : Sync x a) (d : Approx y b) (j : Sync y b) :
    Sync (box x y) (box a b) := by
  have shift {x a} (i : Approx x a) (u : Sync x a) : Sync (wk x) (wk a) :=
    Sync.context (f := wk) (fun _ _ _ _ h => h.mapRen Nat.succ)
      (fun _ _ h => h.mapRen Nat.succ) i u
  exact (((Sync.refl _).app (.var _) (shift e k) (e.mapRen Nat.succ)).app
    (.app (.var _) (e.mapRen Nat.succ)) (shift d j) (d.mapRen Nat.succ)).abs
      (.app (.app (.var _) (e.mapRen Nat.succ)) (d.mapRen Nat.succ))

theorem Support.boxParts (p : Support (box x y) (box x y)) : Support x x ∧ Support y y := by
  constructor
  · refine ⟨.refl _ _,.refl _,?_⟩
    intro u e k
    exact (boxSplit (p.2.2 (boxApprox e (.refl _ _)) (boxSync e k (.refl _ _) (.refl _)))).1
  refine ⟨.refl _ _,.refl _,?_⟩
  intro u e k
  exact (boxSplit (p.2.2 (boxApprox (.refl _ _) e) (boxSync (.refl _ _) (.refl _) e k))).2

theorem Merge.support (m : Merge x y a) (l : Support x x) (r : Support y y) :
    Support a a := by
  obtain ⟨_,p⟩ := supportExists a
  have h := m.2.2 (l.mono p m.1) (r.mono p m.2.1)
  exact ⟨.refl _ _,.refl _,fun _ e k => approxTrans h (p.2.2 e k)⟩

private def copyStep := Selection.beta .skip .skip

private theorem copyRun (a) : copyStep.run (duplicate a) = box a a := by
  change inst (box (v 0) (v 0)) a = _
  rw [inst,boxSub]; rfl

private theorem needCopy (m : Merge x y a) (l : Sol x) (r : Sol y)
    (p : Approx u (duplicate a)) (q : Approx (box x y) (copyStep.run u)) :
    Approx (duplicate a) u := by
  have eq := (copyStep.par u).eqH
  have left := (Shape.app q (Shape.refl false (pick false))).sol (l.back (projL x y))
  have right := (Shape.app q (Shape.refl false (pick true))).sol (r.back (projR x y))
  obtain ⟨v,_,rfl⟩ := sharedShape p ((H.app eq (.refl _)).symm.sol left)
    ((H.app eq (.refl _)).symm.sol right)
  rw [copyRun] at q
  have k := boxSplit q
  exact .app (.refl _ _) (m.2.2 k.1 k.2)

/-- Any pruning of the source whose image covers the mixed result
    must retain the full source, unless the hole can itself be erased. -/
private theorem needInContext (m : Merge x y a) (l : Sol x) (r : Sol y)
    (h : Slot f) : ∃ s : Selection, s.run (f (duplicate a)) = f (box a a) ∧
      ∀ u, Approx u (f (duplicate a)) → Approx (f (box x y)) (s.run u) →
        Approx (f (duplicate a)) u ∨ Approx (f (box x y)) (f bot) := by
  induction h with
  | hole => exact ⟨copyStep,copyRun a,fun _ p q => .inl (needCopy m l r p q)⟩
  | abs _ ih =>
    obtain ⟨s,k,d⟩ := ih
    refine ⟨.abs s,congrArg lam k,?_⟩
    intro u p q
    cases p with
    | erase v _ =>
      exact .inr (.erase (fun w => v ((q.sol w).back ((Selection.abs s).par u).red)) (by simp))
    | abs p =>
      cases q with
      | erase v _ => exact .inr (.erase v (by simp))
      | abs q => exact (d _ p q).imp Shape.abs Shape.abs
  | left _ _ ih =>
    obtain ⟨s,k,d⟩ := ih
    refine ⟨.app s .skip,congrArg (fun t => ap t _) k,?_⟩
    intro u p q
    cases p with
    | erase v _ =>
      exact .inr (.erase (fun w => v ((q.sol w).back ((Selection.app s .skip).par u).red)) (by simp))
    | app p _ =>
      cases q with
      | erase v _ => exact .inr (.erase v (by simp))
      | app q w =>
        exact (d _ p q).imp (fun j => .app j w) (fun j => .app j (.refl _ _))
  | right _ _ ih =>
    obtain ⟨s,k,d⟩ := ih
    refine ⟨.app .skip s,congrArg (ap _) k,?_⟩
    intro u p q
    cases p with
    | erase v _ =>
      exact .inr (.erase (fun w => v ((q.sol w).back ((Selection.app .skip s).par u).red)) (by simp))
    | app _ p =>
      cases q with
      | erase v _ => exact .inr (.erase v (by simp))
      | app w q =>
        exact (d _ p q).imp (fun j => .app w j) (fun j => .app (.refl _ _) j)

/-- Minimality of the mixed result already precludes every smaller
    pruning which agrees under simultaneous developments. -/
theorem Boundary.support (h : Boundary a t) (b : Below a t) (d : ¬ H a t) : Support t t := by
  refine ⟨.refl _ _,.refl _,?_⟩
  intro u p q
  rcases h p (b.trans (.eq q.eqH.symm)) with e|k
  · exact (d (e.trans q.eqH)).elim
  exact forgetTwin k.flip

theorem copySupport (k : Slot f) (p : Protected (f (duplicate a)))
    (m : Merge x y a) (l : Sol x) (r : Sol y)
    (h : Boundary (f (box a a)) (f (box x y)))
    (b : Below (f (box a a)) (f (box x y))) (d : ¬ H (f (box a a)) (f (box x y))) :
    Support (f (duplicate a)) (f (duplicate a)) ∧ Support (f (box x y)) (f (box x y)) ∧
      Support a a ∧ Support x x ∧ Support y y := by
  have live : ¬ Approx (f (box x y)) (f bot) := by
    intro z
    have q := k.eqH (duplicateRed a).eqH
    have blank (v) : Approx bot v := .erase not_sol_bot (by simp)
    have rev := (reciprocal z (k.approx (blank _))).eqH
    exact (d (q.symm.trans ((p (k.approx (blank _)) ((Below.eq q).trans
      (b.trans (.eq rev)))).trans rev.symm)))
  have w := h.support b d
  have pair := (w.hole k live).boxParts
  obtain ⟨s,e,g⟩ := needInContext m l r k
  refine ⟨⟨.refl _ _,.refl _,?_⟩,w,m.support pair.1 pair.2,pair⟩
  intro u i j
  have v := s.pair i
  have f₁ := v.shape.2
  have f₂ := v.sync.mp j
  rw [e] at f₁ f₂
  obtain ⟨_,t⟩ := supportExists (f (box a a))
  have le := w.mono t (k.approx (boxApprox m.1 m.2.1))
  rcases g u i (approxTrans le (t.2.2 f₁ f₂)) with a|z
  · exact a
  exact (live z).elim

end RangeH.Marks
