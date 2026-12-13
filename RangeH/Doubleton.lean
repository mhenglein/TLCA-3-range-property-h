import RangeH.Example
import RangeH.Listing

namespace RangeH

/-- The input of the initial syntactic challenge is a single variable. -/
theorem firstEntry : Code.enumeration.term 0 = Tm.v 0 := by
  change Code.enumerationTerm 0 = _
  rw [Code.enumerationTerm]

theorem concreteTrail : ∃ p : Trail, p.Complete ∧ Worked p.xi := by
  obtain ⟨w⟩ := Code.wire (e := Code.enumeration) Code.enumProgram
  exact ⟨w.trail,w.complete,worked w firstEntry⟩

/-- A reconstruction of Polonsky's result, with the examples under
the very same existential quantifier as the two range statements. -/
theorem polonsky : ∃ f, Doubleton f ∧ Worked f := by
  obtain ⟨p,c,h⟩ := concreteTrail
  exact ⟨p.xi,p.doubleton c,h⟩

theorem problem3 : ¬ RangeProperty := by
  obtain ⟨_,d,_⟩ := polonsky
  exact d.refutes

/-- The two outputs and the domain are explicit in the public statement. -/
theorem exactlyTwo : ∃ f : Tm, Closed f ∧ ¬H (Tm.ap f ident) (Tm.ap f bot) ∧
    ∀ x : Tm, Closed x →
      (H (Tm.ap f x) (Tm.ap f ident) ↔ ¬H (Tm.ap f x) (Tm.ap f bot)) := by
  obtain ⟨f,⟨c,ne,all⟩,_⟩ := polonsky
  refine ⟨f,c,ne,?_⟩
  intro x h
  exact ⟨fun a b => ne (a.symm.trans b),fun b => (all x h).resolve_right b⟩

end RangeH
