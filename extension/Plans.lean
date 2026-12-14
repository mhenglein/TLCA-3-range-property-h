import extension.Paired

/- A fixed plan chooses the redexes of one finite reduction. Its
   restriction to all prunings is coherent, even though two plans
   with the same target need not be the same derivation. -/
namespace RangeH.Marks
open Tm Frontier

/-- An address that no longer matches leaves that subtree alone. -/
inductive Selection where
  | skip
  | abs (p : Selection)
  | app (p q : Selection)
  | beta (p q : Selection)

def Selection.run : Selection → Tm → Tm
  | .abs p, lam b => lam (p.run b)
  | .app p q, ap f a => ap (p.run f) (q.run a)
  | .beta p q, ap (lam b) a => inst (p.run b) (q.run a)
  | _, t => t

variable {a b c d x y z t : Tm}

theorem Selection.par (s : Selection) (a) : Par a (s.run a) := by
  induction s generalizing a with
  | skip => exact .refl _
  | abs _ ih =>
    cases a with
    | lam b => exact .lam (ih b)
    | v | ap => exact .refl _
  | app _ _ ih ik =>
    cases a with
    | ap f x => exact .ap (ih f) (ik x)
    | v | lam => exact .refl _
  | beta _ _ ih ik =>
    cases a with
    | v | lam => exact .refl _
    | ap f x =>
      cases f with
      | lam b => exact .beta (ih b) (ik x)
      | v | ap => exact .refl _

theorem selected (p : Par a b) : ∃ s : Selection, s.run a = b := by
  induction p with
  | var => exact ⟨.skip,rfl⟩
  | lam _ ih =>
    obtain ⟨p,rfl⟩ := ih
    exact ⟨.abs p,rfl⟩
  | ap _ _ ih ik =>
    obtain ⟨p,rfl⟩ := ih
    obtain ⟨q,rfl⟩ := ik
    exact ⟨.app p q,rfl⟩
  | beta _ _ ih ik =>
    obtain ⟨p,rfl⟩ := ih
    obtain ⟨q,rfl⟩ := ik
    exact ⟨.beta p q,rfl⟩

theorem Selection.pair (s : Selection) (e : Approx a b) : Paired a b (s.run a) (s.run b) := by
  induction e generalizing s with
  | erase u _ => exact .erase u (s.par _) (s.par _)
  | var => cases s <;> exact .var _
  | abs p ih =>
    cases s with
    | abs s => exact .abs (ih s)
    | skip | app | beta => exact pairRefl (.abs p)
  | @app f g x y p q ih ik =>
    cases s with
    | skip | abs => exact pairRefl (.app p q)
    | app s t => exact .app (ih s) (ik t)
    | beta s t =>
      cases p with
      | erase d _ =>
        exact .erase (fun h => d h.left) ((Selection.beta s t).par _) ((Selection.beta s t).par _)
      | var => exact pairRefl (.app (.var _) q)
      | app i j => exact pairRefl (.app (.app i j) q)
      | abs p =>
        have h := ih (.abs s)
        cases h with
        | abs h => exact .beta h (ik t)
        | erase d _ _ =>
          exact .erase (fun h => d h.left) ((Selection.beta s t).par _) ((Selection.beta s t).par _)

theorem Selection.joint (s : Selection) (e : Joint x y z) :
    Joint (s.run x) (s.run y) (s.run z) := by
  induction e generalizing s with
  | left u => exact .left (fun k => u (k.back (s.par _).red))
  | right u => exact .right (fun k => u (k.back (s.par _).red))
  | var => cases s <;> exact .var _
  | abs p ih =>
    cases s with
    | abs s => exact .abs (ih s)
    | skip | app | beta => exact .abs p
  | app p q ih ik =>
    cases s with
    | skip | abs => exact .app p q
    | app s t => exact .app (ih s) (ik t)
    | beta s t =>
      cases p with
      | left u => exact .left (fun h => u (h.back ((Selection.beta s t).par _).red).left)
      | right u => exact .right (fun h => u (h.back ((Selection.beta s t).par _).red).left)
      | var => exact .app (.var _) q
      | app i j => exact .app (.app i j) q
      | abs p =>
        have h := ih (.abs s)
        cases h with
        | abs h => exact h.plug (ik t)
        | left u =>
          exact .left (fun k => u ((k.back ((Selection.beta s t).par _).red).left.fwd
            ((Selection.abs s).par _).red))
        | right u =>
          exact .right (fun k => u ((k.back ((Selection.beta s t).par _).red).left.fwd
            ((Selection.abs s).par _).red))

def runPlan : List Selection → Tm → Tm
  | [], t => t
  | s::ss, t => runPlan ss (s.run t)

theorem planRed (ss) (t) : Red t (runPlan ss t) := by
  induction ss generalizing t with
  | nil => exact .refl _
  | cons s _ ih => exact .step (s.par _) (ih _)

theorem redPlan (r : Red a b) : ∃ ss, runPlan ss a = b := by
  induction r with
  | refl => exact ⟨[],rfl⟩
  | step p _ ih =>
    obtain ⟨s,rfl⟩ := selected p
    obtain ⟨ss,rfl⟩ := ih
    exact ⟨s::ss,rfl⟩

theorem planApprox (ss) (e : Approx a b) : Approx (runPlan ss a) (runPlan ss b) := by
  induction ss generalizing a b with
  | nil => exact e
  | cons s _ ih => exact ih (s.pair e).shape.2

theorem planSync (ss) (e : Approx a b) : Sync (runPlan ss a) (runPlan ss b) ↔ Sync a b := by
  induction ss generalizing a b with
  | nil => exact Iff.rfl
  | cons s _ ih => exact (ih (s.pair e).shape.2).trans (s.pair e).sync.symm

theorem planCommon (ss) (k : Common x y z) : Common (runPlan ss x) (runPlan ss y) (runPlan ss z) := by
  refine ⟨planApprox ss k.1,planApprox ss k.2.1,?_⟩
  have j := k.2.2
  clear k
  induction ss generalizing x y z with
  | nil => exact j
  | cons s _ ih => exact ih (s.joint j)

private theorem restrictSupport (i : Support a x) (p : Approx y x)
    (h : Sync y x) : Support a y :=
  ⟨i.2.2 p h,i.2.1.trans h.symm,fun _ e r => i.2.2 (approxTrans e p) (r.trans h)⟩

/-- On prunings of one term, synchronous agreement is exactly
    two-sided structural agreement of the least prunings. -/
theorem supportSync (p : Approx x t) (q : Approx y t)
    (i : Support a x) (j : Support b y) : Sync x y ↔ Twin a b := by
  constructor
  · intro k
    obtain ⟨_,w⟩ := commonExists p q
    have h := w.sync (.refl _ _) k
    exact (restrictSupport i w.1 (h.trans k.symm)).unique (restrictSupport j w.2.1 h)
  intro h
  exact i.2.1.symm.trans ((show Sync a b from ⟨0,h⟩).trans j.2.1)

/-- Reducing a term updates its least pruning by reducing the old
    pruning with the same choices and taking the least pruning again. -/
theorem Support.reduce (u : Support x a) (v : Support y b) (r : Red a b) :
    ∃ z, Red x z ∧ Approx z b ∧ Support y z := by
  obtain ⟨ss,rfl⟩ := redPlan r
  have k := planApprox ss u.1
  exact ⟨_,planRed ss x,k,restrictSupport v k ((planSync ss u.1).mpr u.2.1)⟩

/-- A reduction acts as an order embedding of supported prunings
    when the result of each run is again replaced by its support. -/
theorem supportEmbedding (p : Approx x t) (q : Approx y t)
    (i : Support a x) (j : Support b y) {ss}
    (u : Support c (runPlan ss x)) (v : Support d (runPlan ss y)) :
    Approx a b ↔ Approx c d := by
  have restrict {a x c} (i : Support a x) (u : Support c (runPlan ss x)) :
      Support c (runPlan ss a) := by
    exact restrictSupport u (planApprox ss i.1) ((planSync ss i.1).mpr i.2.1)
  constructor
  · exact fun h => (restrict i u).mono (restrict j v) (planApprox ss h)
  intro h
  obtain ⟨z,w⟩ := commonExists p q
  have m := planCommon ss w
  have d := jointLower u.1 (approxTrans h v.1) m.2.2
  have e := (planSync ss w.1).mp ((u.test m.1).mpr d)
  exact (restrictSupport i w.1 e).mono j w.2.1

end RangeH.Marks
