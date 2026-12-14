import extension.GrowingLimit
import extension.CopySupport

/- Ask whether replacing the argument by bottom can be detected
   after any number of simultaneous developments. A surrounding
   context can bind indices in both sides of a comparison. -/
namespace RangeH.Marks.Clock
open Tm Frontier

variable {C : Tm → Tm} {x y z t f g a b u v : Tm}

theorem pairedSlot (s : Slot C) (h : Paired x y u v) :
    Paired (C x) (C y) (C u) (C v) := by
  induction s with
  | hole => exact h
  | abs _ i => exact .abs i
  | left _ _ i => exact .app i (pairRefl (.refl _ _))
  | right _ _ i => exact .app (pairRefl (.refl _ _)) i

theorem jointSlot (s : Slot C) (h : Joint x y z) : Joint (C x) (C y) (C z) := by
  induction s with
  | hole => exact h
  | abs _ i => exact .abs i
  | left _ _ i => exact .app i (.same _)
  | right _ _ i => exact .app (.same _) i

private theorem sameStep (h : Par x y) : Paired x x y y := by
  induction h with
  | var => exact .var _
  | lam _ i => exact .abs i
  | ap _ _ i j => exact .app i j
  | beta _ _ i j => exact .beta i j

private theorem inOther {f g : Tm → Tm}
    (step : ∀ ⦃a b⦄, Par a b → Paired (f a) (g a) (f b) (g b))
    (smaller : ∀ ⦃a b⦄, Approx a b → Common (f b) (g a) (f a) ∧ Approx (g a) (g b))
    (h : Below a b) (p : Sync (f b) (g b)) : Sync (f a) (g a) := by
  have update {a b} (r : Red a b) : Sync (f a) (g a) ↔ Sync (f b) (g b) := by
    induction r with
    | refl => rfl
    | step k _ i => exact (step k).sync.trans i
  obtain ⟨_,_,i,j,q⟩ := h.directed
  exact (update i).mpr ((smaller q).1.sync (smaller q).2 ((update j).mp p))

private theorem both (p : Approx x y) : Joint x y x ∧ Joint y x x := by
  induction p with
  | var => exact ⟨.var _,.var _⟩
  | erase h => exact ⟨.left h,.right h⟩
  | abs _ i => exact ⟨.abs i.1,.abs i.2⟩
  | app _ _ i j => exact ⟨.app i.1 j.1,.app i.2 j.2⟩

theorem demandLeft (s : Slot C) (e : Approx f g) (h : Below a b)
    (p : Sync (C (ap f b)) (C (ap g b))) : Sync (C (ap f a)) (C (ap g a)) := by
  refine inOther (f := fun x => C (ap f x)) (g := fun x => C (ap g x))
    (fun _ _ k => pairedSlot s (.app (pairRefl e) (sameStep k))) ?_ h p
  intro x y q
  exact ⟨⟨s.approx (.app (.refl _ _) q),s.approx (.app e (.refl _ _)),
    jointSlot s (.app (both e).1 (both q).2)⟩,s.approx (.app (.refl _ _) q)⟩

theorem demandRight (s : Slot C) (e : Approx x y) (h : Below f g)
    (p : Sync (C (ap g x)) (C (ap g y))) : Sync (C (ap f x)) (C (ap f y)) := by
  refine inOther (f := fun t => C (ap t x)) (g := fun t => C (ap t y))
    (fun _ _ k => pairedSlot s (.app (sameStep k) (pairRefl e))) ?_ h p
  intro a b q
  exact ⟨⟨s.approx (.app q (.refl _ _)),s.approx (.app (.refl _ _) e),
    jointSlot s (.app (both q).2 (both e).1)⟩,s.approx (.app q (.refl _ _))⟩

theorem blank (x) : Approx bot x := .erase not_sol_bot (by simp)

theorem demandSlot (s : Slot C) (h : Below x y) (p : Sync (C bot) (C y)) :
    Sync (C bot) (C x) := by
  refine inOther (f := fun _ => C bot) (g := C)
    (fun _ _ k => pairedSlot s (.erase not_sol_bot (.refl _) k)) ?_ h p
  exact fun _ _ k => ⟨⟨.refl _ _,s.approx (blank _),jointSlot s (.left not_sol_bot)⟩,
    s.approx k⟩

/-- Replacing this argument by bottom makes a difference at every
    common stage. The operator is not the identity in H. -/
def Required (x : Tm) : Prop :=
  ∃ f a, x = ap f a ∧ (¬ H f ident) ∧ ¬ Sync (ap f bot) (ap f a)

theorem Required.mono (p : Required x) (s : Sol x) (e : Parts x y) : Required y := by
  obtain ⟨f,a,g,b,rfl,rfl,d,h⟩ := e
  obtain ⟨_,_,z,i,j⟩ := p
  cases z
  refine ⟨_,_,rfl,fun w => i ((comparableIdentity d s.left).mpr (identityIff.mp w)).eqH,?_⟩
  intro k
  exact j (demandSlot (.right f .hole) h (demandRight .hole (blank _) d k))

end RangeH.Marks.Clock
