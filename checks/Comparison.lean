import extension.FixedInputs
import extension.Obstruction
import extension.Preorders
import extension.Antichain
import extension.BinaryTree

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

-- Both ends of the interval reduce from one term and to one term.
example : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ a x y z w, Closed a → Closed y →
      BetaStar a x → BetaStar a z → BetaStar x w → BetaStar z w →
      Shape false x y → Shape false y z → H x y := by
  simp only [← red_iff_beta]
  exact betaCriterion

-- This program need not have finite range.
example : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ f, Closed f → Below (ap f ident) (ap f bot) → H (ap f ident) (ap f bot) :=
  reverseCriterion

example {a b} (l : Below a b) (r : Below b a) (ne : ¬ H a b) :
    ∀ n u, Red a u → ∃ x, Red u x ∧ ∀ y, Red x y → n ≤ liveSize y :=
  fun n _ h => unbounded l r ne n h

example {a b t} (l : Below a b) (r : Below b a) (h : H a t) (p : PartialNormal t) :
    H a b := partialNormalCriterion l r h p

-- Uniqueness is equality of points. The global question is a hypothesis
-- on the right of the equivalence. No answer is assumed.
example {α : Type} (all : List α) (full : ∀ a, a ∈ all) (r : α → α → Prop)
    (refl : ∀ a, r a a) (trans : ∀ {a b c}, r a b → r b c → r a c)
    (z : α) (least : ∀ a, r z a) (only : ∀ a, r a z → a = z) :
    (∃ f, Closed f ∧ ∃ w : α → Tm, (∀ a, Closed (w a)) ∧
      (∀ x, Closed x → ∃ a, H (ap f x) (w a)) ∧
      (∀ a, ∃ x, Closed x ∧ H (ap f x) (w a)) ∧
      (∀ a b, H (w a) (w b) ↔ a = b) ∧
      (∀ a b, Below (w a) (w b) ↔ r a b)) ↔
    ((∀ u v, Below u v → Below v u → H u v) → ∀ a b, r a b → r b a → a = b) :=
  uniqueLeastSpectrum all full refl trans z least only

-- The same equivalence holds at each fixed size from three on.
example (n) (hn : 3 ≤ n) : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ f, ExactRange f n → ∀ x y, Closed x → Closed y →
      Below (ap f x) (ap f y) → Below (ap f y) (ap f x) → H (ap f x) (ap f y) :=
  sizeCriterion n hn

example {x y z} (p : Approx x y) (q : Approx y z)
    (r : BetaStar x z ∨ BetaStar z x) : H x y := by
  simp only [← red_iff_beta] at r
  exact intervalOfRed p q r

example {a b} (l : Below a b) (r : Below b a) (ne : ¬ H a b) :
    ∀ u, Red a u → ∀ n, ∃ f : Fin n → Tm, (∀ i, Red u (f i)) ∧
      (∀ i j, i < j → Approx (f j) (f i)) ∧ (∀ i j, Red (f i) (f j) → i = j) :=
  fun _ p => betaAntichains l r ne p

example {a b} (l : Below a b) (r : Below b a) (ne : ¬ H a b) :
    ∀ n u, Red a u → ∃ x, Red u x ∧ ∀ y, Red x y → n < pendingSize y :=
  fun n _ h => pendingUnbounded l r ne n h

example {b} (l : Below binaryTree b) (r : Below b binaryTree) : H binaryTree b :=
  treeCriterion l r

#print axioms RangeH.Marks.reflectH
#print axioms RangeH.Marks.imageH
#print axioms RangeH.Marks.Family.exact
#print axioms RangeH.Marks.intervalCriterion
#print axioms RangeH.Marks.closedCriterion
#print axioms RangeH.Marks.threeOfPair
#print axioms RangeH.Marks.threeCriterion
#print axioms RangeH.Marks.finiteCriterion
#print axioms RangeH.Marks.sandwich
#print axioms RangeH.Marks.betaCriterion
#print axioms RangeH.Marks.fixedInputs
#print axioms RangeH.Marks.reverseCriterion
#print axioms RangeH.Marks.openTest
#print axioms RangeH.Marks.liveZero
#print axioms RangeH.Marks.liveCompare
#print axioms RangeH.Marks.unbounded
#print axioms RangeH.Marks.boundedCriterion
#print axioms RangeH.Marks.PartialNormal.bound
#print axioms RangeH.Marks.partialNormalCriterion
#print axioms RangeH.Marks.preorderTags
#print axioms RangeH.Marks.uniqueLeastSpectrum
#print axioms RangeH.Marks.unabsH
#print axioms RangeH.Marks.sizeCriterion
#print axioms RangeH.Marks.Grows.unbounded
#print axioms RangeH.Marks.liveGrows
#print axioms RangeH.Marks.comparableTwin
#print axioms RangeH.Marks.intervalOfRed
#print axioms RangeH.Marks.betaAntichains
#print axioms RangeH.Marks.boundedWidthCriterion
#print axioms RangeH.Marks.pendingUnbounded
#print axioms RangeH.Marks.pendingCriterion
#print axioms RangeH.Marks.treeUnfold
#print axioms RangeH.Marks.treeCriterion
#print axioms RangeH.Marks.splitNeutral
#print axioms RangeH.Marks.treeGrowth
