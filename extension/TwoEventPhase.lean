import extension.TwoEventClasses

/- A finite deterministic recurrence can use signed auxiliary prices.
   Only a single coordinate must bound operand openings. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Classes

variable {ι : Type}
def value (k : Nat → Int) (w : Word) := (w.map k).sum

def Shift (f : ι → Nat → Int) (next : ι → ι) (p q : Word) :=
  ∀ i, value (f i) q = value (f (next i)) p

def Common (f : ι → Nat → Int) (next : ι → ι) :=
  ∀ i, f i 0 + f i 1 = f (next i) 0 + f (next i) 1 ∧
       f i 2 + f i 3 = f (next i) 2 + f (next i) 3

variable {f : ι → Nat → Int} {t : ι → ι}
theorem shiftClosed (g : Common f t) : ClosedUnder (Shift f t) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro a b x y h k i
    have d := h i
    have e := k i
    simp only [value,List.map_append,List.sum_append] at *
    omega
  intro p q h c i
  obtain ⟨_,_⟩ := g i
  have d := h i
  cases c <;> simp [tick,value] at * <;> omega

def Similar (f : ι → Nat → Int) (p q : Word) := ∀ i, value (f i) p = value (f i) q

theorem prediction (f : ι → Nat → Int) (t : ι → ι) :
    Predicts (Shift f t) (Similar f) where
  eq := ⟨fun _ _ => rfl,fun h i => (h i).symm,fun h k i => (h i).trans (k i)⟩
  next := by
    intro _ _ _ _ h a b i
    exact (a i).trans ((h (t i)).trans (b i).symm)

theorem fuelBound (g : Nat → Int) (n : ∀ i, 0 ≤ g i) (k : 1 ≤ g 2) (v : Word) :
    (Operand.fuel v : Int) ≤ value g v := by
  induction v with
  | nil => exact Int.le_refl _
  | cons a v i =>
    have := n a
    by_cases p : a = 2
    · subst a
      simp [Operand.fuel,value] at *
      omega
    simp [Operand.fuel,value,p] at *
    omega

theorem phases {x y a b : L} {P Q : List Word} (g : Common f t) (i : ι)
    (n : ∀ j, 0 ≤ f i j) (k : 1 ≤ f i 2) (l : Match Eq x y)
    (p : Trip P x a) (q : Trip Q y b) (r : Match (Shift f t) b a)
    (c : Aim) : c.agrees x.raw y.raw a.raw b.raw := by
  apply separate (shiftClosed g) l p q r _ c
  intro u
  refine ⟨(value (f i) u).toNat+1,?_⟩
  intro v h _
  have := least h (prediction f t) i
  have := fuelBound _ n k v
  omega

end RangeH.Marks.Clock.TwoEvent.History.Classes
