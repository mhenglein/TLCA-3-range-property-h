import extension.TwoEventGrid

/- Signed prices on constructor histories. All four bracket prices
   are zero. Zero at every live position of some reduct is invariant
   under changing the reduction and passes down a price match. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Signed
open Frontier

abbrev Rate := Nat → Int

def amount (f : Rate) (p : Word) := (p.map (fun i => if i < 4 then 0 else f i)).sum
def AtRate (f g : Rate) (p q : Word) := amount f p = amount g q
def nil : Rate := fun _ => 0
def Dormant (f : Rate) (x : L) := Match (AtRate f nil) x x
def Dies (f : Rate) (x : L) := ∃ P y, Trip P x y ∧ Dormant f y

variable {f g j k : Rate} {x y a b u v : L} {P Q : List Word}

@[simp] theorem zero (p) : amount nil p = 0 := by
  induction p <;> simp_all [amount,nil]

theorem closed (f g) : ClosedUnder (AtRate f g) := by
  refine ⟨rfl,?_,?_⟩
  · intro _ _ _ _ h l
    simp [AtRate,amount] at *
    omega
  intro _ _ h c
  cases c <;> simpa [AtRate,amount,tick] using h

private theorem copy (l : Match (AtRate f g) x y) (e : Dormant g y) :
    Dormant f x := by
  induction l with
  | erase h => exact .erase h
  | var _ h =>
    cases e with
    | erase d => exact (d (.var _ _)).elim
    | var _ k => exact .var _ (by simp [AtRate] at h k ⊢; omega)
  | abs h p i =>
    cases e with
    | erase d => exact .erase (fun s => d ((Shape.abs p.raw).sol s))
    | abs k e => exact .abs (by simp [AtRate] at h k ⊢; omega) (i e)
  | app h p q i j =>
    cases e with
    | erase d => exact .erase (fun s => d ((Shape.app p.raw q.raw).sol s))
    | app k e r => exact .app (by simp [AtRate] at h k ⊢; omega) (i e) (j r)

private theorem toRight (l : Match (AtRate nil f) x y) (e : Twin x.raw y.raw) :
    Dormant f y := by
  induction l with
  | erase h => exact .erase (fun s => h (e.flip.sol s))
  | var _ h => exact .var _ (by simp [AtRate] at h ⊢; omega)
  | abs h p i =>
    cases e with
    | erase _ g => exact .erase (g rfl)
    | abs e => exact .abs (by simp [AtRate] at h ⊢; omega) (i e)
  | app h _ _ i j =>
    cases e with
    | erase _ g => exact .erase (g rfl)
    | app e r => exact .app (by simp [AtRate] at h ⊢; omega) (i e) (j r)

private theorem flip (d : Dormant f x) : Match (AtRate nil f) x x := by
  have aux {x y} (k : Match (AtRate f nil) x y) (e : x = y) :
      Match (AtRate nil f) x y := by
    induction k with
    | erase h => exact .erase h
    | var _ h => cases e; exact .var _ (Eq.symm h)
    | abs h _ i => cases e; exact .abs (Eq.symm h) (i rfl)
    | app h _ _ i j => cases e; exact .app (Eq.symm h) (i rfl) (j rfl)
  exact aux d rfl

theorem Dormant.forward (d : Dormant f x) (p : Trip P x y) : Dormant f y := by
  obtain ⟨_,_,_,k,_,t,_⟩ := p.follow (closed ..) (flip d)
  exact toRight k (t (.refl _ _))

theorem Dies.forward (d : Dies f x) (p : Trip P x y) : Dies f y := by
  obtain ⟨_,_,q,h⟩ := d
  obtain ⟨_,s,t⟩ := p.square q
  exact ⟨_,_,s,h.forward t⟩

theorem Dies.back (d : Dies f y) (p : Trip P x y) : Dies f x := by
  obtain ⟨_,_,q,h⟩ := d
  exact ⟨_,_,p.concat q,h⟩

theorem Dies.down (d : Dies g y) (l : Match (AtRate f g) x y) : Dies f x := by
  obtain ⟨_,_,q,h⟩ := d
  obtain ⟨_,_,p,k,_⟩ := q.follow (closed ..) l
  exact ⟨_,_,p,copy k h⟩

theorem atSame (f) (l : Match Eq x y) : Match (AtRate f f) x y := by
  induction l with
  | erase h => exact .erase h
  | var _ h => exact .var _ (congrArg _ h)
  | abs h _ i => exact .abs (congrArg _ h) i
  | app h _ _ i j => exact .app (congrArg _ h) i j

structure Return (x y a b : L) : Prop where
  direct : Match Eq x y
  ways : ∃ P Q, Trip P x a ∧ Trip Q y b
  reverse : Approx b.raw a.raw

theorem transfer (s : Return x y a b) (h : Match (AtRate f g) b a) (e : Dies g y) :
    Dies f y := by
  obtain ⟨_,_,p,q⟩ := s.ways
  exact (((e.down (atSame _ s.direct)).forward p).down h).back q

end RangeH.Marks.Clock.TwoEvent.History.Signed
