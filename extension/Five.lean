import extension.FiniteOrders
import extension.MeetBound

/- Two incomparable middle points, both below every upper point.
   With at least two upper points, neither pair has an interpolant. -/
namespace RangeH.Marks
open Tm Guard Code Frontier Spaced

variable {α : Type} {r : Pointed α} {f : Tm} {v : α → Tm}

theorem Presents.antisymmetric (p : Presents r f v) : AntisymmetricImage f := by
  intro x y hx hy h k
  obtain ⟨a,ha⟩ := p.covers x hx
  obtain ⟨b,hb⟩ := p.covers y hy
  have eq := r.anti ((p.order _ _).mp ((Below.congr ha hb).mp h))
    ((p.order _ _).mp ((Below.congr hb ha).mp k))
  exact ha.trans (((p.equal _ _).mpr eq).trans hb.symm)

def Gap (r : Pointed α) (a b c d : α) : Prop :=
  r.le a c ∧ r.le a d ∧ r.le b c ∧ r.le b d ∧
  ¬ ∃ i, r.le a i ∧ r.le b i ∧ r.le i c ∧ r.le i d

/-- Pass the obstruction from a finite diagram to actual closed inputs.
    Both the upper and lower pair are bounded in the range. -/
theorem Presents.failure (p : Presents r f v) {a b c d} (h : Gap r a b c d) :
    ¬ HasMeets f ∧ ¬ HasJoins f := by
  obtain ⟨x,hx,ax⟩ := p.hits a
  obtain ⟨y,hy,by'⟩ := p.hits b
  obtain ⟨z,hz,cz⟩ := p.hits c
  obtain ⟨w,hw,dw⟩ := p.hits d
  have cmp {u t i j} (s : H u (v i)) (g : H t (v j)) : Below u t ↔ r.le i j :=
    (Below.congr s g).trans (p.order _ _)
  obtain ⟨ac,ad,bc,bd,missing⟩ := h
  have l := (cmp ax cz).mpr ac
  have m := (cmp ax dw).mpr ad
  have n := (cmp by' cz).mpr bc
  have o := (cmp by' dw).mpr bd
  constructor
  · intro law
    obtain ⟨t,ht,bound⟩ := law z w hz hw
    obtain ⟨i,hi⟩ := p.covers t ht
    have lo := (bound t ht).mp (.refl _)
    exact missing ⟨i,(cmp ax hi).mp ((bound x hx).mpr ⟨l,m⟩),
      (cmp by' hi).mp ((bound y hy).mpr ⟨n,o⟩),(cmp hi cz).mp lo.1,(cmp hi dw).mp lo.2⟩
  · intro law
    obtain ⟨t,ht,bound⟩ := law x y hx hy
    obtain ⟨i,hi⟩ := p.covers t ht
    have up := (bound t ht).mp (.refl _)
    exact missing ⟨i,(cmp ax hi).mp up.1,(cmp by' hi).mp up.2,
      (cmp hi cz).mp ((bound z hz).mpr ⟨l,n⟩),(cmp hi dw).mp ((bound w hw).mpr ⟨m,o⟩)⟩

def forkLe {n : Nat} (i j : Fin n) : Prop :=
  i.val = 0 ∨ i = j ∨ (i.val ≤ 2 ∧ 3 ≤ j.val)

def diagram (n : Nat) (h : 5 ≤ n) : Pointed (Fin n) where
  all := List.ofFn id
  full i := by simp
  le := forkLe
  refl _ := .inr (.inl rfl)
  trans := by intro i j k; unfold forkLe; omega
  anti := by intro i j; unfold forkLe; omega
  zero := ⟨0,by omega⟩
  least _ := .inl rfl

theorem diagramGap (n) (h : 5 ≤ n) :
    Gap (diagram n h) ⟨1,by omega⟩ ⟨2,by omega⟩ ⟨3,by omega⟩ ⟨4,by omega⟩ := by
  refine ⟨.inr (.inr ⟨by simp,by simp⟩),.inr (.inr ⟨by simp,by simp⟩),
    .inr (.inr ⟨by simp,by simp⟩),.inr (.inr ⟨by simp,by simp⟩),?_⟩
  rintro ⟨i,a,b,c,d⟩
  simp only [diagram,forkLe,Fin.ext_iff] at a b c d
  omega

theorem counterexamples (n) (h : 5 ≤ n) :
    ∃ f, ExactRange f n ∧ AntisymmetricImage f ∧ ¬ HasMeets f ∧ ¬ HasJoins f := by
  obtain ⟨g,_,p⟩ := finiteOrders (diagram n h)
  exact ⟨g,p.exact,p.antisymmetric,p.failure (diagramGap _ h)⟩

theorem five :
    ∃ f, ExactRange f 5 ∧ AntisymmetricImage f ∧ ¬ HasMeets f ∧ ¬ HasJoins f :=
  counterexamples 5 (Nat.le_refl _)

/-- Exactly the possible finite sizes for failure of binary meets. -/
theorem meetSpectrum (n : Nat) :
    (∃ f, ExactRange f n ∧ ¬ HasMeets f) ↔ 5 ≤ n := by
  constructor
  · rintro ⟨_,r,h⟩
    exact meetSizeBound r h
  · intro h
    obtain ⟨g,e,_,m,_⟩ := counterexamples n h
    exact ⟨g,e,m⟩

end RangeH.Marks

#print axioms RangeH.Marks.advanceRed
#print axioms RangeH.Marks.advanceTwice
#print axioms RangeH.Marks.probeToken
#print axioms RangeH.Marks.probeBot
#print axioms RangeH.Marks.waitProg
#print axioms RangeH.Marks.stageProg
#print axioms RangeH.Marks.runProbe
#print axioms RangeH.Marks.quoteProbe
#print axioms RangeH.Marks.rejectShort
#print axioms RangeH.Marks.atHead
#print axioms RangeH.Marks.Marked.probeNext
#print axioms RangeH.Marks.intercept
#print axioms RangeH.Marks.compile
#print axioms RangeH.Marks.Machine.exhaustive
#print axioms RangeH.Marks.reflect
#print axioms RangeH.Marks.imageOrder
#print axioms RangeH.Marks.aboveBottom
#print axioms RangeH.Marks.packageProgram
#print axioms RangeH.Marks.packageMarked
#print axioms RangeH.Marks.family
#print axioms RangeH.Marks.Pointed.tagOrder
#print axioms RangeH.Marks.finiteOrders
#print axioms RangeH.Marks.orderSpectrum
#print axioms RangeH.Marks.Presents.exact
#print axioms RangeH.Marks.Presents.failure
#print axioms RangeH.Marks.diagramGap
#print axioms RangeH.Marks.counterexamples
#print axioms RangeH.Marks.five
#print axioms RangeH.Marks.meetSpectrum
