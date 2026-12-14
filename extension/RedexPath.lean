import extension.RedexColour

/- A structural obstruction in any return. Give the initial redexes
   names. At the other end link the names still present at corresponding
   positions. A discrepancy requires a path between the two sets used
   in the reductions. -/
namespace RangeH.Marks.Clock
namespace Colour
open RangeH.Marks.Clock.Colour.Tree

variable {α β : Type} {x y u v : Tree α} {s t : Nat → Tree α}
  {P Q : α → Prop} {E : α → α → Prop} {start : Bool}

def paint (f : α → β) : Tree α → Tree β
  | var i => var i
  | abs b => abs (paint f b)
  | app t a => app (paint f t) (paint f a)
  | old k b a => old (f k) (paint f b) (paint f a)

@[simp] theorem rawPaint (f : α → β) (x) : (paint f x).raw = x.raw := by
  induction x <;> simp_all [paint, Tree.raw]

theorem Initial.paint (h : Initial x) (f : α → β) : Initial (Colour.paint f x) := by
  induction x with
  | var => trivial
  | abs _ i => exact i h
  | app g _ i j =>
    refine ⟨?_,i h.2.1,j h.2.2⟩
    cases g <;> exact h.1
  | old _ _ _ i j => exact ⟨i h.1,j h.2⟩

private theorem paintRename (f : α → β) (x r) :
    paint f (rename r x) = rename r (paint f x) := by
  induction x generalizing r <;> simp_all [paint,rename]

private theorem paintSubst (f : α → β) (x s) :
    paint f (subst s x) = subst (fun j => paint f (s j)) (paint f x) := by
  have sh (s : Nat → Tree α) :
      (fun j => paint f (shift s j)) = shift (fun j => paint f (s j)) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact paintRename _ _ _
  induction x generalizing s <;> simp_all [paint,subst]

private theorem paintInsert (f : α → β) (b a) :
    paint f (insert b a) = insert (paint f b) (paint f a) := by
  unfold insert
  rw [paintSubst]
  congr 1
  funext i
  cases i <;> rfl

theorem Step.map (h : Step P x y) {f : α → β} {R : β → Prop} (g : ∀ i, P i → R (f i)) :
    Step R (paint f x) (paint f y) := by
  induction h with
  | var => exact .var _
  | abs _ i => exact .abs i
  | app _ _ i j => exact .app i j
  | keep _ _ i j => exact .keep i j
  | fire h _ _ i j => rw [paintInsert]; exact .fire (g _ h) i j
  | new _ _ i j => rw [paintInsert]; exact .new i j

theorem Steps.map (h : Steps P x y) {f : α → β} {R : β → Prop} (g : ∀ i, P i → R (f i)) :
    Steps R (paint f x) (paint f y) := by
  induction h with
  | refl => exact .refl _
  | step p _ i => exact .step (p.map g) i

theorem Match.map (h : Match start E x y) {f : α → β} {R : β → β → Prop}
    (g : ∀ i j, E i j → R (f i) (f j)) : Match start R (paint f x) (paint f y) := by
  induction h with
  | erase e => exact .erase (by simpa only [rawPaint])
  | var => exact .var _
  | abs _ i => exact .abs i
  | app _ _ i j => exact .app i j
  | old h _ _ i j => exact .old (g _ _ h) i j
  | left h _ _ i j => exact .left h i j
  | right h _ _ i j => exact .right h i j

/-- Includes the empty path. -/
inductive Path (E : α → α → Prop) (i : α) : α → Prop where
  | refl : Path E i i
  | step {j k} : Path E i j → E j k → Path E i k

def Cut (P Q : α → Prop) (E : α → α → Prop) (f : α → Bool) :=
  (∀ i, P i → f i = true) ∧ (∀ i, Q i → f i = false) ∧
    ∀ i j, E i j → f i = true → f j = true

def Clash (P Q : α → Prop) (E : α → α → Prop) :=
  ∃ i j, P i ∧ Q j ∧ Path E i j

theorem cutCriterion : (∃ f, Cut P Q E f) ↔ ¬ Clash P Q E := by
  constructor
  · rintro ⟨f,p,q,k⟩ ⟨i,j,g,h,e⟩
    have z : f j = true := by
      clear h
      induction e with
      | refl => exact p _ g
      | step _ s a => exact k _ _ s a
    rw [q _ h] at z
    cases z
  intro h
  classical
  let reach (j) := ∃ i, P i ∧ Path E i j
  refine ⟨fun j => decide (reach j),?_,?_,?_⟩
  · exact fun i p => decide_eq_true ⟨i,p,.refl⟩
  · intro j q
    apply decide_eq_false
    rintro ⟨i,p,e⟩
    exact h ⟨i,j,p,q,e⟩
  intro i j e a
  obtain ⟨k,p,g⟩ := of_decide_eq_true a
  exact decide_eq_true ⟨k,p,g.step e⟩

theorem cutSync (a : Initial x) (b : Initial y) (h : Match true Eq x y)
    (l : Steps P x u) (r : Steps Q y v) (w : Match false E v u)
    {f} (c : Cut P Q E f) : Sync x.raw y.raw ∧ Sync v.raw u.raw := by
  have k : Related true (paint f x) (paint f y) :=
    h.map (fun _ _ e => congrArg f e)
  have z : Related false (paint f v) (paint f u) := w.map c.2.2
  simpa only [rawPaint] using compatibleColour (a.paint f) (b.paint f) k
    (l.map c.1) (r.map c.2.1) z

/-- If either comparison disagrees at every common stage, every return
    has a path from a name contracted below to one contracted above.
    The edge direction is from the upper reduct to the lower one. -/
theorem clash (a : Initial x) (b : Initial y) (h : Match true Eq x y)
    (l : Steps P x u) (r : Steps Q y v) (w : Match false E v u)
    (bad : ¬ (Sync x.raw y.raw ∧ Sync v.raw u.raw)) : Clash P Q E := by
  refine Classical.byContradiction fun d => ?_
  obtain ⟨_,k⟩ := cutCriterion.mpr d
  exact bad (cutSync a b h l r w k)

theorem strictClash (a : Initial x) (b : Initial y) (h : Match true Eq x y)
    (l : Steps P x u) (r : Steps Q y v) (w : Match false E v u)
    (bad : ¬ H x.raw y.raw) : ∃ i j, P i ∧ Q j ∧ Path E i j :=
  clash a b h l r w (fun z => bad z.1.eqH)

end Colour
end RangeH.Marks.Clock
