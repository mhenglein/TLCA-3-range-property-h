import RangeH.Capture
namespace RangeH
open Tm

/-- One pass of parallel development. It need not produce a normal form. -/
abbrev pass := Par.complete

def passes : Nat → Tm → Tm
  | 0, t => t
  | n+1, t => passes n (pass t)

theorem passPar {a b} (p : Par a b) (n : Nat) :
    Par (passes n a) (passes n b) := by
  induction n generalizing a b with
  | zero => exact p
  | succ _ ih => exact ih (Par.complete_of_par (Par.complete_of_par p))

theorem Red.cofinal {t u} (h : Red t u) : ∃ n, Red u (passes n t) := by
  induction h with
  | refl => exact ⟨0,.refl _⟩
  | step p _ ih =>
    obtain ⟨n,q⟩ := ih
    exact ⟨n+1,q.trans (passPar (Par.complete_of_par p) n).red⟩

theorem passRed (t) : Red t (pass t) := (Par.complete_refl t).red

theorem passesRed (t n) : Red t (passes n t) := by
  induction n generalizing t with
  | zero => exact .refl _
  | succ _ ih => exact (passRed t).trans (ih _)

theorem Sol.eventually {t} (h : Sol t) : ∃ n, Hnf (passes n t) := by
  obtain ⟨_,r,u⟩ := sol_iff_hnf.mp h
  obtain ⟨n,k⟩ := r.cofinal
  exact ⟨n,u.red k⟩

theorem solPass (t) : Sol (pass t) ↔ Sol t :=
  ⟨fun h => h.back (passRed t),fun h => h.fwd (passRed t)⟩

inductive Found : Tm → Nat → Prop where
  | here {t} : Hnf t → Found t (weight t)
  | later {t k} : (¬ Hnf t) → Found (pass t) k → Found t k

theorem Sol.found {t} (h : Sol t) : ∃ k, Found t k := by
  obtain ⟨n,e⟩ := h.eventually
  clear h
  induction n generalizing t with
  | zero => exact ⟨_,.here e⟩
  | succ n ih =>
    by_cases z : Hnf t
    · exact ⟨_,.here z⟩
    obtain ⟨k,hk⟩ := ih (t := pass t) e
    exact ⟨_,.later z hk⟩

theorem Found.correct {t k} (h : Found t k) : ∃ u, Red t u ∧ Hnf u ∧ weight u = k := by
  induction h with
  | here h => exact ⟨_,.refl _,h,rfl⟩
  | later _ _ ih =>
    obtain ⟨_,r,h,e⟩ := ih
    exact ⟨_,(passRed _).trans r,h,e⟩

theorem Found.result {t k} (h : Found t k) (c : Closed t) : Result (block k t) := by
  obtain ⟨_,r,h,e⟩ := h.correct
  exact capture c r h (Nat.le_of_eq e)

def neutralB : Tm → Bool
  | v _ => true
  | ap f _ => neutralB f
  | lam _ => false

def headB : Tm → Bool
  | v _ => true
  | ap f _ => neutralB f
  | lam t => headB t

theorem neutralB_spec {t} : neutralB t = true ↔ Neutral t := by
  induction t with
  | v i => exact ⟨fun _ => .var i,fun _ => rfl⟩
  | ap f a ih _ =>
    refine ⟨fun h => .app (ih.mp h),?_⟩
    intro h; cases h with | app k => exact ih.mpr k
  | lam => constructor <;> intro h <;> cases h

theorem headB_spec {t} : headB t = true ↔ Hnf t := by
  induction t with
  | v i => exact ⟨fun _ => .neu (.var i),fun _ => rfl⟩
  | ap f a _ _ =>
    refine ⟨fun h => .neu (.app (neutralB_spec.mp h)),?_⟩
    intro h
    cases h with
    | neu n => cases n with | app k => exact neutralB_spec.mpr k
  | lam _ ih =>
    refine ⟨fun h => .abs (ih.mp h),?_⟩
    intro h
    cases h with
    | neu n => cases n
    | abs h => exact ih.mpr h

end RangeH
