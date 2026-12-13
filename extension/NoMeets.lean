import extension.MeetExample

/- Internal bounds of finite ranges, always using H and Frontier.Below. -/
namespace RangeH.Meets
open Tm Guard Code Frontier Spaced

def less (i j : Fin 7) := ∀ c : Fin 4, marked i c → marked j c

instance (i j : Fin 7) : Decidable (less i j) := by
  unfold less marked
  infer_instance

theorem rowAntisymmetric : ∀ i j : Fin 7, less i j → less j i → i = j := by decide

/-- Common lower bounds of the last two rows are exactly rows 0, 1 and 2. -/
theorem common : ∀ i : Fin 7, (less i 5 ∧ less i 6) ↔ (i = 0 ∨ i = 1 ∨ i = 2) := by
  decide

theorem missing : ¬ ∃ i : Fin 7, (less i 5 ∧ less i 6) ∧ less 1 i ∧ less 2 i := by
  decide

noncomputable def val (p : Trail) (i : Fin 7) := vector p cells (marked i)

theorem valClosed (p : Trail) (i) : Closed (val p i) :=
  tupleClosed (v := fun j => ap p.xi (bit (marked i j))) (fun _ => ⟨p.closedXi,bitClosed _⟩) _

theorem valOrder (p : Trail) (i j) : Below (val p i) (val p j) ↔ less i j :=
  vectorOrder p hasCell _ _

theorem valEq (p : Trail) (i j) : H (val p i) (val p j) ↔ i = j := by
  constructor
  · intro h
    exact rowAntisymmetric i j ((valOrder p i j).mp (.eq h)) ((valOrder p j i).mp (.eq h.symm))
  · rintro rfl
    exact .refl _

structure Seven (p : Trail) (f : Tm) : Prop where
  closed : Closed f
  reduce : ∀ x, Red (ap f x) (tests p x)
  hits : ∀ i, H (ap f (input i)) (val p i)
  covers : ∀ x, Closed x → ∃ i, H (ap f x) (val p i)

theorem construct : ∃ p : Trail, p.Complete ∧ Doubleton p.xi ∧ ∃ f, Seven p f := by
  obtain ⟨w⟩ := Spaced.compile (e := Code.enumeration) Code.enumProgram
  obtain ⟨f,hf,r⟩ := program w.trail
  have eq {x} (hx : Closed x) {i} (m : ∀ j, outputAt w.trail x j ↔ marked i j) :
      H (ap f x) (val w.trail i) :=
    (r x).eqH.trans (tupleH (fun j => encode w.complete (closedQueries hx j) _ (m j)) cells)
  refine ⟨w.trail,w.complete,w.trail.doubleton w.complete,f,hf,r,
    fun i => eq (inputClosed i) (hit w i),?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := exhaust w hx
  exact ⟨i,eq hx hi⟩

variable {p : Trail} {f : Tm}

theorem Seven.exact (h : Seven p f) : ExactRange f 7 :=
  ⟨h.closed,val p,fun i => ⟨_,inputClosed i,h.hits i⟩,
    fun i j n e => n ((valEq p i j).mp e),h.covers⟩

theorem labelsOrder {x y i j} (a : H x (val p i)) (b : H y (val p j)) :
    Below x y ↔ less i j :=
  (Below.congr a b).trans (valOrder p _ _)

theorem Seven.antisymmetric (h : Seven p f) : AntisymmetricImage f := by
  intro x y hx hy le ge
  obtain ⟨i,a⟩ := h.covers x hx
  obtain ⟨j,b⟩ := h.covers y hy
  have eq := rowAntisymmetric i j ((labelsOrder a b).mp le) ((labelsOrder b a).mp ge)
  exact a.trans (((valEq p i j).mpr eq).trans b.symm)

def NoInterpolation (f : Tm) :=
  ¬ ∃ m, Closed m ∧ Below (ap f (input 1)) (ap f m) ∧ Below (ap f (input 2)) (ap f m) ∧
    Below (ap f m) (ap f (input 5)) ∧ Below (ap f m) (ap f (input 6))

theorem Seven.noInterpolation (h : Seven p f) : NoInterpolation f := by
  rintro ⟨m,hm,a,b,c,d⟩
  obtain ⟨i,e⟩ := h.covers m hm
  exact missing ⟨i,⟨(labelsOrder e (h.hits 5)).mp c,(labelsOrder e (h.hits 6)).mp d⟩,
    (labelsOrder (h.hits 1) e).mp a,(labelsOrder (h.hits 2) e).mp b⟩

theorem Seven.cross (h : Seven p f) {i} (a : i = 1 ∨ i = 2) :
    Below (ap f (input i)) (ap f (input 5)) ∧ Below (ap f (input i)) (ap f (input 6)) := by
  rw [labelsOrder (h.hits i) (h.hits 5),labelsOrder (h.hits i) (h.hits 6)]
  exact (common i).mpr (.inr a)

theorem Seven.noMeets (h : Seven p f) : ¬ HasMeets f := by
  intro law
  obtain ⟨m,hm,s⟩ := law _ _ (inputClosed 5) (inputClosed 6)
  exact h.noInterpolation ⟨m,hm,
    (s _ (inputClosed 1)).mpr (h.cross (.inl rfl)),
    (s _ (inputClosed 2)).mpr (h.cross (.inr rfl)),
    (s m hm).mp (.refl _)⟩

/-- The same four rows also refute joins, here even for a bounded pair. -/
theorem Seven.noJoins (h : Seven p f) : ¬ HasJoins f := by
  intro law
  obtain ⟨j,hj,s⟩ := law _ _ (inputClosed 1) (inputClosed 2)
  have a := h.cross (.inl rfl)
  have b := h.cross (.inr rfl)
  have u := (s j hj).mp (.refl _)
  exact h.noInterpolation ⟨j,hj,u.1,u.2,
    (s _ (inputClosed 5)).mpr ⟨a.1,b.1⟩,
    (s _ (inputClosed 6)).mpr ⟨a.2,b.2⟩⟩

theorem sevenCounterexample : ∃ f, ExactRange f 7 ∧ AntisymmetricImage f ∧
    ¬ HasMeets f ∧ ¬ HasJoins f := by
  obtain ⟨_,_,_,f,h⟩ := construct
  exact ⟨f,h.exact,h.antisymmetric,h.noMeets,h.noJoins⟩

theorem notUniversalMeets : ¬ ∀ f n, ExactRange f n → HasMeets f := by
  obtain ⟨f,r,_,h,_⟩ := sevenCounterexample
  exact fun law => h (law f 7 r)

end RangeH.Meets

#print axioms RangeH.Meets.aligned
#print axioms RangeH.Meets.longRuns
#print axioms RangeH.Meets.headClash
#print axioms RangeH.Meets.strictPrefix
#print axioms RangeH.Meets.twoStrict
#print axioms RangeH.Meets.monoYes
#print axioms RangeH.Meets.lowerTests
#print axioms RangeH.Meets.forced
#print axioms RangeH.Meets.incompatible
#print axioms RangeH.Meets.exhaust
#print axioms RangeH.Meets.witnessReductions
#print axioms RangeH.Meets.hit
#print axioms RangeH.Meets.common
#print axioms RangeH.Meets.missing
#print axioms RangeH.Meets.valOrder
#print axioms RangeH.Meets.valEq
#print axioms RangeH.Meets.construct
#print axioms RangeH.Meets.Seven.exact
#print axioms RangeH.Meets.Seven.antisymmetric
#print axioms RangeH.Meets.Seven.noInterpolation
#print axioms RangeH.Meets.Seven.noMeets
#print axioms RangeH.Meets.Seven.noJoins
#print axioms RangeH.Meets.sevenCounterexample
#print axioms RangeH.Meets.notUniversalMeets
