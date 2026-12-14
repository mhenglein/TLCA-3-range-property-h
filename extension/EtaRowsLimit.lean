import extension.EtaRows

/- Every complete development can be followed by enough steps
   to leave just the initial call below a longer sequence of
   variable-headed applications. Their pending size stays fixed. -/
namespace RangeH.Marks.Clock.EtaRows
open Tm Frontier Guard

def layer (x) := lam (ap (ap (v 0) ident) (lam (ap (v 0) x)))

def layers : Nat → Tm
  | 0 => call 0
  | n+1 => layer (layers n)

theorem layerStep : Red (pass (call 0)) (layer (call 0)) := by
  have start : Red (pass (call 0)) (out 0) := .beta _ _
  have tail : Red (call 1) (call 0) := (iterRed 1).apR
  have endStep : Red (ap V (call 0)) (lam (ap (v 0) (call 0))) := .beta _ _
  exact start.trans ((tail.apR.trans endStep).apR.lam)

theorem layerPasses (n x) : passes n (layer x) = layer (passes n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (pass x)

theorem unfoldLayers (n) : Red (passes n (call 0)) (layers n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have p := passesMono layerStep n
    rw [layerPasses] at p
    exact p.trans ih.apR.lam.apR.lam

theorem layerSize (x) : pendingSize (layer x) = pendingSize x := by
  have n : Neutral (ap (v 0) ident) := .app (.var _)
  have s : pendingSize ident = 0 := by rw [ident,pendingSize,pendingSize]
  simp [layer,pendingSize,n,s,Neutral.var 0]

theorem layersSize (n) : pendingSize (layers n) = pendingSize (call 0) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (layerSize _).trans ih

theorem noTie : ¬ Tied (call 0) := by
  rintro ⟨_,l,r,e⟩
  apply e
  apply pendingCriterion l r (.refl _) (pendingSize (call 0))
  intro t h
  obtain ⟨n,d⟩ := h.cofinal
  exact ⟨_,d.trans (unfoldLayers n),Nat.le_of_eq (layersSize n)⟩

/-- Successive rows may exceed any prescribed margin over the
    length of the preceding complete run. The length bound on j
    gives rowActive and the calls in rowDemand occur at depth zero. -/
theorem nested (margin : Nat → Nat) :
    ∃ f : Nat → Tm, f 0 = call 0 ∧ (∀ i, Sol (f i)) ∧
      ∀ i, ∃ n u j, Complete n (f i) u ∧ Inside u (f (i+1)) ∧ f (i+1) = row j ∧
        (n + margin i + 1) + (n + margin i + 1) ≤ j := by
  let D := {t : Tm // t = call 0 ∨ ∃ n, t = row n}
  have reach (t : D) : ∃ n u j, Complete n t.val u ∧ Inside u (row j) := by
    rcases t with ⟨_,rfl|⟨m,rfl⟩⟩
    · exact ⟨1,out 0,0,⟨.next (opens 0) (.nil _),fun _ h => by cases h⟩,
        (Inside.refl _).under.right⟩
    exact ⟨_,_,m+1,finish m,((Inside.refl _).under.right.next (opens (m+1))).under.right⟩
  have step (i : Nat) (t : D) :
      ∃ a : D, ∃ n u j, Complete n t.val u ∧ Inside u a.val ∧ a.val = row j ∧
        (n + margin i + 1) + (n + margin i + 1) ≤ j := by
    obtain ⟨n,u,j,h,w⟩ := reach t
    let k := n + margin i + 1
    let m := k+k+j
    exact ⟨⟨_,.inr ⟨m,rfl⟩⟩,n,u,m,h,visit w (by unfold m; omega),rfl,Nat.le_add_right ..⟩
  let f (i) := Nat.rec (motive := fun _ => D) ⟨_,.inl rfl⟩ (fun j t => (step j t).choose) i
  refine ⟨fun i => (f i).val,rfl,?_,fun i => (step i (f i)).choose_spec⟩
  intro i
  change Sol (f i).val
  rcases (f i).property with h|⟨_,h⟩
  · rw [h]; exact live ..
  rw [h]
  exact rowLive ..

end RangeH.Marks.Clock.EtaRows
