import extension.Comparison

open RangeH RangeH.Tm RangeH.Frontier RangeH.Marks

-- The equivalences have no assumed antisymmetry rule and use the original H.
example : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ x y z, Shape false x y → Shape false y z → H x z → H x y :=
  intervalCriterion

example : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ f n, ExactRange f n → ∀ x y, Closed x → Closed y →
      Below (ap f x) (ap f y) → Below (ap f y) (ap f x) → H (ap f x) (ap f y) :=
  finiteCriterion

example : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ f, ExactRange f 3 → ∀ x y, Closed x → Closed y →
      Below (ap f x) (ap f y) → Below (ap f y) (ap f x) → H (ap f x) (ap f y) :=
  threeCriterion

-- Both kinds of reflection on tags, independently of any finite order.
example (p : Route) {a b} (ca : Closed a) (cb : Closed b) :
    (H (ap p.xi (token a)) (ap p.xi (token b)) ↔ H a b) ∧
    (Below (ap p.xi (token a)) (ap p.xi (token b)) ↔ Below a b) :=
  ⟨imageH p ca cb, imageOrder p ca cb⟩

#print axioms RangeH.Marks.reflectH
#print axioms RangeH.Marks.imageH
#print axioms RangeH.Marks.Family.exact
#print axioms RangeH.Marks.intervalCriterion
#print axioms RangeH.Marks.closedCriterion
#print axioms RangeH.Marks.threeOfPair
#print axioms RangeH.Marks.threeCriterion
#print axioms RangeH.Marks.finiteCriterion
