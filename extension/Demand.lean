import extension.Paired

/- Which part of an open term must be kept after supplying its
   arguments? Here the prunings act on the program, not the arguments.
   Their least representative varies monotonically even under Below. -/
namespace RangeH.Marks
open Tm Frontier

variable {x y z a b t u w : Tm} {s r : Env}

private theorem jointLeft (e : Approx a b) : Joint a b a := by
  induction e with
  | var => exact .var _
  | abs _ ih => exact .abs ih
  | app _ _ ih ik => exact .app ih ik
  | erase h _ => exact .left h

private theorem jointRight (e : Approx a b) : Joint b a a := by
  induction e with
  | var => exact .var _
  | abs _ ih => exact .abs ih
  | app _ _ ih ik => exact .app ih ik
  | erase h _ => exact .right h

/-- Replacing the inputs by structural prunings never makes more
    of the program necessary for a simultaneous match. -/
theorem demandApprox (p : Approx u t) (h : ∀ i, Approx (s i) (r i))
    (d : Sync (sub r u) (sub r t)) : Sync (sub s u) (sub s t) := by
  have j := (jointLeft p).substAll (r := r) (s := s) (t := s) (fun i => jointRight (h i))
  have c : Common (sub r u) (sub s t) (sub s u) :=
    ⟨(Shape.refl _ _).mapSub h,p.mapSub (fun _ => .refl _ _),j⟩
  exact c.sync ((Shape.refl _ _).mapSub h) d

theorem demandSteps (p : Approx u t) (h : ∀ i, Par (s i) (r i)) :
    Sync (sub s u) (sub s t) ↔ Sync (sub r u) (sub r t) := by
  have same {a b} (j : Par a b) : Paired a a b b := by
    induction j with
    | var => exact .var _
    | lam _ ih => exact .abs ih
    | ap _ _ ih ik => exact .app ih ik
    | beta _ _ ih ik => exact .beta ih ik
  exact ((pairRefl p).mapSub (s := s) (r := r) (fun i => same (h i))).sync

private theorem demandRed (p : Approx u t) (h : Red a b) :
    Sync (inst u a) (inst t a) ↔ Sync (inst u b) (inst t b) := by
  induction h with
  | refl => exact Iff.rfl
  | @step a y z j _ ih =>
    apply Iff.trans _ ih
    apply demandSteps (s := push a v) (r := push y v) p
    intro i
    cases i with
    | zero => exact j
    | succ i => exact .var i

/-- For any one directed comparison, observations made by pruning
    the program containing its input can only increase. -/
theorem demandBelow (p : Approx u t) (h : Below a b) (d : Sync (inst u b) (inst t b)) :
    Sync (inst u a) (inst t a) := by
  obtain ⟨x,y,i,j,k⟩ := h.directed
  apply (demandRed p i).mpr
  refine demandApprox (s := push x v) (r := push y v) p ?_ ((demandRed p j).mp d)
  intro n
  cases n with
  | zero => exact k
  | succ i => exact .var i

/-- Least piece of t needed at argument a, ordered by raw structural
    approximation. It can be strictly smaller than the support of t. -/
def Demand (a u t : Tm) := Approx u t ∧ Sync (inst u a) (inst t a) ∧
  ∀ ⦃w⦄, Approx w t → Sync (inst w a) (inst t a) → Approx u w

theorem demandExists (a t) : ∃ u, Demand a u t := by
  obtain ⟨u,p,h,k⟩ := pruningMinimum (x := t) (P := fun x => Sync (inst x a) (inst t a))
    (.refl _)
  refine ⟨u,p,h,?_⟩
  intro w d e
  obtain ⟨z,m⟩ := commonExists d p
  have c : Common (inst w a) (inst u a) (inst z a) :=
    ⟨m.1.plug (.refl _ _),m.2.1.plug (.refl _ _),m.2.2.plug (.same _)⟩
  have q := (c.sync (p.plug (.refl _ _)) e).trans h
  exact approxTrans (forgetTwin (k m.2.1 q).flip) m.1

theorem Demand.mono (p : Demand a u t) (q : Demand b w t) (h : Below a b) : Approx u w :=
  p.2.2 q.1 (demandBelow q.1 h q.2.1)

theorem Demand.matching (p : Demand a u t) (q : Demand b w t)
    (h : Below a b) (k : Below b a) : Twin u w :=
  reciprocal (p.mono q h) (q.mono p k)

theorem Demand.support (p : Demand a u t) (k : Support x t) : Approx u x :=
  p.2.2 k.1 (k.2.1.subst k.1 _)

end RangeH.Marks
