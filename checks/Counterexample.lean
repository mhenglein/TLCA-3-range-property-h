import extension.NoLattice

open RangeH RangeH.Tm RangeH.Frontier RangeH.Spaced

-- The counterexample has no implicit classifier, program or order assumptions.
example : ∃ f, Closed f ∧
    (∃ v : Fin 3 → Tm, (∀ i, Closed (v i)) ∧
      (∀ i, H (ap f (witness i)) (v i)) ∧
      (∀ i j, H (v i) (v j) ↔ i = j) ∧
      (∀ i j, Below (v i) (v j) ↔ i = 0 ∨ i = j) ∧
      ∀ x, Closed x → ∃ i, H (ap f x) (v i)) ∧
    ¬ ∃ z, Closed z ∧ Below (ap f ident) (ap f z) ∧ Below (ap f (lam ident)) (ap f z) := by
  obtain ⟨p,_,_,f,r⟩ := fork
  refine ⟨f,r.closed,⟨value p,?_,r.hits,valueEq p,valueOrder p,r.covers⟩,r.noUpper⟩
  intro i
  exact Code.boxBdd (a := ap p.xi (bit (i = 1))) (b := ap p.xi (bit (i = 2)))
    ⟨p.closedXi,bitClosed _⟩ ⟨p.closedXi,bitClosed _⟩

example : ∃ p : Trail, Doubleton p.xi ∧
    (∀ x, Closed x → H (ap p.xi x) (ap p.xi ident) →
      ¬ H (ap p.xi (ap x bot)) (ap p.xi ident)) ∧
    ∃ f, ExactRange f 3 ∧ ∀ x, Red (ap f x) (Guard.box (ap p.xi x) (ap p.xi (ap x bot))) := by
  obtain ⟨p,c,e,f,r⟩ := fork
  exact ⟨p,p.doubleton c,e,f,r.exactlyThree,r.reduces⟩

example : ¬ ∀ (f : Tm) (n : Nat), ExactRange f n →
    (∀ x y, Closed x → Closed y → Below (ap f x) (ap f y) →
      Below (ap f y) (ap f x) → H (ap f x) (ap f y)) ∧
    (∀ x y, Closed x → Closed y → ∃ j, Closed j ∧ ∀ z, Closed z →
      (Below (ap f j) (ap f z) ↔ Below (ap f x) (ap f z) ∧ Below (ap f y) (ap f z))) ∧
    (∀ x y, Closed x → Closed y → ∃ m, Closed m ∧ ∀ z, Closed z →
      (Below (ap f z) (ap f m) ↔ Below (ap f z) (ap f x) ∧ Below (ap f z) (ap f y))) :=
  notUniversalLattice
