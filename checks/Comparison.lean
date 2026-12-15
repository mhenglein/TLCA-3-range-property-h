import extension.FixedInputs
import extension.Obstruction
import extension.Preorders
import extension.Antichain
import extension.BinaryTree
import extension.TiedMeets
import extension.ParallelPeak
import extension.Mixed
import extension.CopyRate
import extension.CopySupport
import extension.SupportHeight
import extension.Demand
import extension.Register
import extension.TwoProbes
import extension.OneTurn
import extension.RedexLadder
import extension.Recurring
import extension.Cofinal
import extension.RunExamples
import extension.WrappedStages
import extension.OffsetExample
import extension.GrowingLimit
import extension.DemandExamples
import extension.MaskedRows
import extension.EtaRowsLimit
import extension.EtaForward
import extension.SharedArgument
import extension.PaddedTest
import extension.LongColumn
import extension.RepackedRepeat
import extension.AdjacentNormal
import extension.AdjacentGap
import extension.DoubleInput
import extension.DoubleRows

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

-- A single ordinary reduction to a complete development suffices.
example : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ x y z n, Closed x → Closed y → Closed z →
      Shape false x y → Shape false y z → BetaStar z (passes n x) → H x y := by
  simp only [← red_iff_beta]
  exact passCriterion

example {a b} (l : Below a b) (r : Below b a) (ne : ¬ H a b) :
    ∃ c, 0 < c ∧ ∀ n w, BetaStar (passes (n*c) a) w → 2*n ≤ pendingSize w := by
  simp only [← red_iff_beta]
  exact pendingLinear l r ne

example {x y z m n} (e : Approx x y) (d : Approx y z)
    (r : Rounds m z (passes n x) ∨ Rounds m x (passes n z)) (le : m ≤ n) :
    H x y := by
  rcases r with r|r
  · exact shortReturn e d (.inl ⟨_,r,.refl _ _⟩) le
  · exact shortReturn e d (.inr ⟨_,r,.refl _ _⟩) le

-- In a shortest remaining interval, both offsets are positive.
-- A test for any shorter return includes all simultaneous developments.
example : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ x y z n p, Closed x → Closed y → Closed z →
      Shape false x y → Shape false y z → 0 < n → 0 < p →
      (∃ u, Rounds (n+p) z u ∧ Approx u (passes n x)) →
      (∃ v, Rounds (n+p) x v ∧ Approx (passes p z) v) →
      (∀ k m q, m < n+p → ¬ (Timed m q (passes k z) (passes k x) ∨
        Dual m q (passes k z) (passes k x))) → H x y := by
  refine tightCriterion.trans ?_
  constructor
  · intro h x y z n p a b c e d i j l r f
    exact h x y z n p a b c e d ⟨i,j,l,r,f⟩
  · intro h x y z n p a b c e d t
    exact h x y z n p a b c e d t.pos t.other t.down t.up t.minimal

-- No fixed finite horizon suffices, even with a one-step fork and join.
example (n : Nat) :
    ∃ t x z w, Closed t ∧ Par t x ∧ Par t z ∧ Par x w ∧ Par z w ∧
      Shape false x z ∧ (∀ k, k < n+3 → ¬ Shape true (passes k x) (passes k z)) ∧
      passes (n+3) x = passes (n+3) z ∧
      passes (n+4) x = ident ∧ passes (n+4) z = ident ∧
      ∀ y, Shape false x y → passes (n+4) y = ident :=
  delayedPeak n

example (n : Nat) :
    ∃ x z, Closed x ∧ Closed z ∧ Approx x z ∧
      (∃ u, Rounds 2 z u ∧ Approx u (pass x)) ∧
      (∃ v, Rounds 2 x v ∧ Approx (pass z) v) ∧
      (∀ k, (∃ m q, m < 2 ∧ (Timed m q (passes k z) (passes k x) ∨
        Dual m q (passes k z) (passes k x))) ↔ n+2 ≤ k) ∧
      ∀ y, Approx x y → Approx y z → H y ident :=
  delayedShortcut n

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

-- Missing meets at the five-value minimum force the whole diagram.
open RangeH.Spaced

example {f} (r : ExactRange f 5) (bad : ¬ HasMeets f) :
    AntisymmetricImage f ∧ ∃ v : Fin 5 → Tm,
      (∀ x, Closed x → ∃ i, H (ap f x) (v i)) ∧
      (∀ i, ∃ x, Closed x ∧ H (ap f x) (v i)) ∧
      (∀ i j, H (v i) (v j) ↔ i = j) ∧
      (∀ i j, Below (v i) (v j) ↔ i.val = 0 ∨ i = j ∨ (i.val ≤ 2 ∧ 3 ≤ j.val)) := by
  obtain ⟨v,p⟩ := fiveShape r bad
  exact ⟨p.antisymmetric,v,p.covers,p.hits,p.equal,p.order⟩

-- The only possible six-point failure of both laws repeats one point,
-- preserving distinctness in H and the prescribed comparison on all six.
example {f} (r : ExactRange f 6) (bad : ¬ HasMeets f) (fail : ¬ AntisymmetricImage f) :
    ∃ (k : Fin 5) (w : Fin 6 → Tm), (∀ a, Closed (w a)) ∧
      (∀ x, Closed x → ∃ a, H (ap f x) (w a)) ∧
      (∀ a, ∃ x, Closed x ∧ H (ap f x) (w a)) ∧
      (∀ a b, H (w a) (w b) ↔ a = b) ∧
      (∀ a b, Below (w a) (w b) ↔ forkLe (Fin.cases k id a) (Fin.cases k id b)) :=
  sixShape r bad fail

example (n : Nat) :
    (∃ f, ExactRange f n ∧ ¬ HasMeets f ∧ ¬ AntisymmetricImage f) ↔
      6 ≤ n ∧ ¬ (∀ a b, Below a b → Below b a → H a b) :=
  tiedMeetSpectrum n

-- Even with an arbitrary lower branch, lifting along the upper
-- branch gives equality. A sufficiently late stage cannot lift back
-- to the current one in a strict mutual pair.
example {a x y z} (r : BetaStar a x) (p : Transport z a)
    (e : Approx x y) (d : Approx y z) : H x y :=
  transportPeak (red_iff_beta.mpr r) p e d

example {a b} (l : Below a b) (r : Below b a) (ne : ¬ H a b) :
    ∃ c, 0 < c ∧ ∀ n w, BetaStar (passes (n+c) a) w →
      ¬ (∃ t, Transport w t ∧ Approx t (passes n a)) := by
  simp only [← red_iff_beta]
  exact liftRate l r ne

open RangeH.Guard

-- All solvable prunings must be H-equal to the argument for the
-- duplication step to admit lifting. Even mere H-matching forces this.
example (a) :
    (∀ u, Approx u (box a a) → ∃ t, Approx t (duplicate a) ∧ H u t) ↔
    (∀ v, Approx v a → Sol v → H v a) :=
  ⟨necessaryForCopy,fun h _ e => ((copyCriterion a).mpr h).prune e⟩

example : ∃ x y, Closed x ∧ Closed y ∧ BetaStar x y ∧ ¬ Liftable y x := by
  simp only [← red_iff_beta]
  exact copyGap

-- A local test for the original question. The whole expressions are
-- closed. The context may capture indices in the copied terms.
example : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ ⦃f⦄, Slot f → ∀ a x y, Closed (f (duplicate a)) → Closed (f (box x y)) →
      (∀ ⦃u⦄, Shape false u (f (duplicate a)) → Below (f (duplicate a)) u →
        H (f (duplicate a)) u) →
      Shape false x a → Shape false y a → Sol x → Sol y → (¬ H x y) →
      Below (f (box a a)) (f (box x y)) → H (f (box a a)) (f (box x y)) :=
  mixedCriterion

-- The shared term can be chosen structurally least. Proper prunings of
-- the mixed result cannot stay in a different mutually comparable class.
example : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ ⦃f⦄, Slot f → ∀ a x y, Closed (f (duplicate a)) → Closed (f (box x y)) →
      (∀ ⦃u⦄, Approx u (f (duplicate a)) → Below (f (duplicate a)) u →
        H (f (duplicate a)) u) →
      (Approx x a ∧ Approx y a ∧ ∀ ⦃t⦄, Approx x t → Approx y t → Approx a t) →
      Sol x → Sol y → (¬ H x y) →
      (∀ ⦃u⦄, Approx u (f (box x y)) → Below (f (box a a)) u →
        H (f (box a a)) u ∨ Twin u (f (box x y))) →
      Below (f (box a a)) (f (box x y)) → H (f (box a a)) (f (box x y)) :=
  boundaryCriterion

-- A least structural pruning agrees after the same finite number
-- of complete developments. No converse to Sync.eqH is assumed.
example (t) : ∃ s, Approx s t ∧ (∃ n, Twin (passes n s) (passes n t)) ∧
    ∀ ⦃u⦄, Approx u t → (∃ n, Twin (passes n u) (passes n t)) → Approx s u :=
  supportExists t

example {x y t a b c d} (p : Approx x t) (q : Approx y t)
    (i : Support a x) (j : Support b y) {ss}
    (u : Support c (runPlan ss x)) (v : Support d (runPlan ss y)) :
    (Sync x y ↔ Twin a b) ∧ (Approx a b ↔ Approx c d) :=
  ⟨supportSync p q i j,supportEmbedding p q i j u v⟩

example {f a x y} (k : Slot f) (p : Protected (f (duplicate a)))
    (m : Merge x y a) (l : Sol x) (r : Sol y)
    (h : Boundary (f (box a a)) (f (box x y)))
    (b : Below (f (box a a)) (f (box x y))) (d : ¬ H (f (box a a)) (f (box x y))) :
    Support (f (duplicate a)) (f (duplicate a)) ∧ Support (f (box x y)) (f (box x y)) ∧
      Support a a ∧ Support x x ∧ Support y y :=
  copySupport k p m l r h b d

example {a b} (l : Below a b) (r : Below b a) (d : ¬ H a b) :
    ∃ c, 0 < c ∧ ∀ n w, BetaStar (passes (n+c) a) w →
      supportHeight (passes n a) + 2 ≤ supportHeight w := by
  simp only [← red_iff_beta]
  exact heightRate l r d

-- Monotonicity for Below concerns a pruning of the open template.
example {a b} (l : Below a b) (r : Below b a) (t) :
    ∃ x y, Demand a x t ∧ Demand b y t ∧ Twin x y := by
  obtain ⟨_,p⟩ := demandExists a t
  obtain ⟨_,q⟩ := demandExists b t
  exact ⟨_,_,p,q,p.matching q l r⟩

-- All terms, even open ones, embed in a fixed structural upper cone
-- on which every template test gives the same answer at every stage.
example (x y) : (H (Register.hide x) (Register.hide y) ↔ H x y) ∧
    (Below (Register.hide x) (Register.hide y) ↔ Below x y) ∧
    (∀ u t, Demand (Register.hide x) u t ↔ Demand (Register.hide y) u t) ∧
    (∀ u t n, Approx u t →
      (Twin (passes n (inst u (Register.hide x))) (passes n (inst t (Register.hide x))) ↔
       Twin (passes n (inst u (Register.hide y))) (passes n (inst t (Register.hide y))))) :=
  ⟨Register.equal,Register.order,fun _ _ => Register.demands x y,
    fun _ _ n p => ⟨Register.template p x y n,Register.template p y x n⟩⟩

example : ∃ b, Closed b ∧ (∀ x y, Approx b x → Approx b y →
    ∀ u t, Demand x u t ↔ Demand y u t) ∧
    ((∀ a c, Below a c → Below c a → H a c) ↔
      ∀ a c, Approx b a → Approx b c → Below a c → Below c a → H a c) := by
  refine ⟨_,Register.hideClosed co,?_,Register.criterion⟩
  intro x y p q u t
  obtain ⟨a,rfl⟩ := Register.cone.mp p
  obtain ⟨b,rfl⟩ := Register.cone.mp q
  exact Register.demands a b

-- The root is the only redex. Any solvable pruning must be literally
-- the same syntax. The source itself may be unsolvable.
example {t} (p : Closed t) :
    ∃ b x, Closed (ap (lam b) x) ∧ OneRedex.Normal (lam b) ∧ OneRedex.Normal x ∧
      BetaStar (inst b x) t ∧ (∀ u, Approx u (ap (lam b) x) → Sol u → u = ap (lam b) x) :=
  ⟨_,_,OneRedex.sourceClosed p,OneRedex.driverNormal,OneRedex.codeNormal t,
    red_iff_beta.mp (OneRedex.executes p),fun _ e s => OneRedex.rigid p e s⟩

example : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ a b, Closed a → Closed b → Shape false a b → Sol a → (¬ Shape true a b) →
      (∀ u, Shape false u b → Sol u → Shape true u a ∨ u = b) → Below b a → H b a :=
  OneRedex.twoCriterion

-- Only the second use of the code loses the bound variable of I.
example : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ f, Closed f →
      let a := lam (ap (OneRedex.enc 0 f) (ap (v 0) (lam (v 0))))
      let b := lam (ap (OneRedex.enc 0 f) (ap (v 0) (lam bot)))
      let t := ap (ap a OneRedex.test) (ap a ident)
      let m := ap (ap a OneRedex.test) (ap b ident)
      Below t m → H t m :=
  OneRedex.criterion

-- The pair of inputs in this finite-range test is fixed independently
-- of the program and the size. The range itself counts ALL closed inputs.
example (n) (hn : 3 ≤ n) : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ t, Closed t → ExactRange (OneRedex.source t) n →
      let a := ap (OneRedex.source t) (lam (lam (v 1)))
      let b := ap (OneRedex.source t) (lam (lam (v 0)))
      Below a b → Below b a → H a b :=
  OneRedex.probeCriterion n hn

section RootEvents
open RangeH.Marks.Clock

example {n} {x y : L} (h : Link Eq x y)
    (r : ∃ a b, Flow n x a ∧ Flow n y b ∧ Link (Skew 0) b a) :
    ∃ j, Shape true (passes j x.raw) (passes j y.raw) :=
  compatible ⟨h,r⟩

example {x y} (l : Shape false x y) (r : Below y x)
    (h : ∃ k, ∀ a m v, Inside x a → Sol a → Turns m a v → m ≤ k) :
    ∃ j, Shape true (passes j x) (passes j y) := boundedTurns l r h

example {x y} (l : Below x y) (r : Below y x) (e : ¬ H x y) :
    ∃ u v, Red x u ∧ Red y v ∧ Shape false u v ∧ ∀ k : Nat,
      ∃ a b m t w, Inside u a ∧ Inside v b ∧ Shape false a b ∧ Below b a ∧
        (¬ H a b) ∧ Sol a ∧ Sol b ∧ k < m ∧ Turns m a t ∧ Turns m b w :=
  strictWitness l r e

example {a b} (h : Clock.Core 0 a) (p : Below a b) (q : Below b a) : H a b :=
  h.separates p q

example : ∃ a, Closed a ∧ (∀ b, Below a b → Below b a → H a b) ∧
    ∀ i u, Red (passes i a) u → 2*i+2 ≤ pendingSize u :=
  ⟨_,Growing.closed,fun _ => Growing.separates,fun i _ => Growing.permanent i⟩

end RootEvents

-- Two oriented graph tests. At the end of either diagram,
-- Edge v u is defined by surviving names at live addresses.
section
open Clock.Colour

example {α} {x y u v : Tree α} {P Q : α → Prop}
    (a : Initial x) (b : Initial y) (m : Match true Eq x y)
    (l : Steps P x u) (r : Steps Q y v) (w : Shape false v.raw u.raw)
    (d : ¬ H x.raw y.raw) :
    ∃ i j, P i ∧ Q j ∧ Path (Edge v u) i j :=
  returnPath a b m l r w d

example {α} {x u v : Tree α} {P Q : α → Prop} {b : Tm}
    (a : Initial x) (l : Steps P x u) (r : Steps Q x v)
    (p : Shape false v.raw b) (q : Shape false b u.raw) (d : ¬ H v.raw b) :
    ∃ i j, P i ∧ Q j ∧ Path (Edge v u) i j :=
  strictIntervalPath a l r p q d

example {α} {x u v : Tree α} {P Q : α → Prop}
    (a : Initial x) (l : Steps P x u) (r : Steps Q x v)
    (p : Shape false v.raw u.raw) (c : ¬ Clash P Q (Edge v u)) :
    ∃ n, Shape true (passes n v.raw) (passes n u.raw) := by
  obtain ⟨_,k⟩ := cutCriterion.mpr c
  exact (cutSync a a (.self _) l r (matchExact p) k).2

open Ladder in
example (n : Nat) :
    Shape false (lower n).raw (upper n).raw ∧
    ¬ Shape true (lower n).raw (upper n).raw ∧
    pass (lower n).raw = ident ∧ pass (upper n).raw = ident ∧
    ∀ k, Walk n k (n+1) ↔ k = n+1 :=
  ⟨(endpoints n).raw,distinct n,(afterOne n).1,(afterOne n).2,exactLength n⟩
end

section RunLoss
open RangeH.Marks.Clock

example {x y u v} (l : Shape false x y) (p : BetaStar x u)
    (q : BetaStar y v) (r : Shape false v u)
    (h : (∃ m, ∀ k, Loss x u k → k ≤ m) ∨ (∃ m, ∀ k, Loss y v k → k ≤ m)) :
    (∃ i, Shape true (passes i x) (passes i y)) ∧
    (∃ j, Shape true (passes j v) (passes j u)) := by
  have a := red_iff_beta.mpr p
  have b := red_iff_beta.mpr q
  apply limitedAgreement l a b r
  rcases h with ⟨_,g⟩|⟨_,g⟩
  · exact .inl ⟨_,a,g⟩
  exact .inr ⟨_,b,g⟩

example {t u v x ps qs} (l : Serial t ps u) (r : Serial t qs v)
    (a : Shape false v x) (b : Shape false x u)
    (h : (∀ p ∈ ps, ∃ k w, Turns k (inst p.body p.arg) w ∧ Outside p.ctx.localDepth w) ∨
      (∀ q ∈ qs, ∃ k w, Turns k (inst q.body q.arg) w ∧ Outside q.ctx.localDepth w)) :
    H v x := by
  have z : Limited t u ∨ Limited t v :=
    h.imp (fun g => ⟨_,l.budget g⟩) (fun g => ⟨_,r.budget g⟩)
  exact ((limitedAgreement (.refl _ _) l.red r.red (approxTrans a b) z).2.interval a b).eqH

example {p q : Contraction} {t} (s : p.start = q.start)
    (l : Shape false q.finish t) (r : Shape false t p.finish) : H q.finish t :=
  (flatInterval (s ▸ Flat.single p) (Flat.single q) l r).2

example {a b} (l : Below a b) (r : Below b a) (e : ¬ H a b) :
    ∃ x y, Red a x ∧ Red b y ∧ Shape false x y ∧ Below y x ∧
      ∀ u v ps qs, Serial x ps u → Serial y qs v → Shape false v u →
        (∃ p ∈ ps, Persistent p) ∧ (∃ q ∈ qs, Persistent q) :=
  persistentWitness l r e

open Recurring in
example :
    Closed source ∧ Serial source [outer] upper ∧ Serial source [inner] lower ∧
    outer.ctx ≠ inner.ctx ∧ Shape false lower upper ∧ ¬ Shape true lower upper ∧
    pass lower = pass upper ∧ ∀ k, Loss source lower k ∧ Loss source upper k :=
  ⟨closed,selected.1,selected.2.1,selected.2.2,comparison,distinct,afterOne,both⟩

end RunLoss

section OneArm
open RangeH.Marks.Clock

example {t u} (r : BetaStar t u) :
    (∀ k, Loss t u k → k ≤ 0) ↔ Shape true t u := by
  have p := red_iff_beta.mpr r
  exact ⟨fun h => (zeroLoss p).mp ⟨p,h⟩,fun h => ((zeroLoss p).mpr h).2⟩

example {x y u v ps qs} (l : Shape false x y) (p : Serial x ps u)
    (q : Serial y qs v) (r : Shape false v u)
    (h : ¬ ((∃ i, Shape true (passes i x) (passes i y)) ∧
      (∃ j, Shape true (passes j v) (passes j u)))) :
    (∃ g ∈ ps, Creates g) ∧ (∃ g ∈ qs, Creates g) :=
  Disagree.creates ⟨l,p.red,q.red,r,h⟩ p q

example {x y u v} {p : Contraction} (l : Shape false x y)
    (i : BetaStar x u) (j : BetaStar y v) (r : Shape false v u)
    (e : (x = p.start ∧ u = p.finish) ∨ (y = p.start ∧ v = p.finish))
    (h : ¬ H x y) :
    ∃ a, p.arg = Tm.lam a ∧ ∀ k m, HeadTest.face k k m p.body = true →
      HeadTest.face k k m a = true :=
  Disagree.single ⟨l,red_iff_beta.mpr i,red_iff_beta.mpr j,r,fun w => h w.1.eqH⟩ e

example {x y u v a} {C : Context}
    (l : Shape false x y) (i : BetaStar x u) (j : BetaStar y v) (r : Shape false v u)
    (e : (x = C.atTerm (ap delta a) ∧ u = C.atTerm (ap a a)) ∨
      (y = C.atTerm (ap delta a) ∧ v = C.atTerm (ap a a))) :
    (∃ s, Shape true (passes s x) (passes s y)) ∧
    (∃ t, Shape true (passes t v) (passes t u)) :=
  deltaAgreement l (red_iff_beta.mpr i) (red_iff_beta.mpr j) r e

example {x y u v a b} {C : Context}
    (l : Shape false x y) (i : BetaStar x u) (j : BetaStar y v) (r : Shape false v u)
    (e : (x = C.atTerm (ap (lam b) a) ∧ u = C.atTerm (inst b a)) ∨
      (y = C.atTerm (ap (lam b) a) ∧ v = C.atTerm (inst b a)))
    (h : HeadChain.Feed b ∨ (OneRedex.Normal (lam b) ∧ Closed (lam b))) :
    Sync x y ∧ Sync v u := by
  have p := red_iff_beta.mpr i
  have q := red_iff_beta.mpr j
  rcases h with h|⟨d,c⟩
  · exact feedAgreement (p := ⟨C,b,a⟩) h l p q r e
  exact normalAgreement (p := ⟨C,b,a⟩) d c l p q r e

end OneArm

section Restrictions
open RangeH.Marks.Clock RangeH.Marks.Clock.Rule

example {x y u v} (g : Rule)
    (k : ∀ ⦃b d s t⦄, Shape false b d → Shape false s t →
      Sol (ap (lam b) s) → g.use d t → g.use b s)
    (w : ∀ ⦃b s⦄, g.use b s → g.depth (inst b s) ≤ max (g.depth b) (g.depth s))
    (l : Shape false x y) (p : BetaStar x u) (q : BetaStar y v)
    (r : Shape false v u) (h : g.Path x u ∨ g.Path y v) :
    (∃ i, Shape true (passes i x) (passes i y)) ∧
    (∃ j, Shape true (passes j v) (passes j u)) :=
  Rule.either k w l (red_iff_beta.mpr p) (red_iff_beta.mpr q) r h

example {x y u v ps qs} (l : Shape false x y) (p : Serial x ps u)
    (q : Serial y qs v) (r : Shape false v u)
    (h : ¬ ((∃ i, Shape true (passes i x) (passes i y)) ∧
      (∃ j, Shape true (passes j v) (passes j u)))) :
    (∃ p ∈ ps, ¬ ∃ c, Frame c 0 p.body ∧ Offers c p.arg) ∧
    (∃ p ∈ qs, ¬ ∃ c, Frame c 0 p.body ∧ Offers c p.arg) :=
  Disagree.outside ⟨l,p.red,q.red,r,h⟩ framesDown framesBounded p q

example {a b x y} (p : BetaStar a b) (q : BetaStar a x)
    (l : Shape false x y) (r : Shape false y b) (h : frames.Path a b ∨ frames.Path a x) :
    Sync x y ∧ H x y :=
  framesInterval (red_iff_beta.mpr p) (red_iff_beta.mpr q) l r h

example (a b : Tm) : frames.Dev
    (ap (lam (Guard.box (ap (v 0) (v 0)) (wk a))) (Copies.program b))
    (Guard.box (ap (Copies.program b) (Copies.program b)) a) :=
  Copies.unfoldStep a b

example (C : Context) (a n) {x y}
    (p : BetaStar (C.atTerm (ap (Copies.program a) (Copies.program a))) x)
    (l : Shape false x y) (r : Shape false y (C.atTerm (Copies.unrolled a n))) : H x y :=
  Copies.compare C a n (red_iff_beta.mpr p) l r

example {a b} (l : Below a b) (r : Below b a) (ne : ¬ H a b) :
    ∃ c, 0 < c ∧ ∀ n w, BetaStar (passes (n+c) a) w →
      ∀ g : Rule, g.Down → g.Bounded → ∀ z, g.Path (passes n a) z → ¬ Shape false w z := by
  obtain ⟨c,h,e⟩ := Rule.escape l r ne
  exact ⟨c,h,fun n w p => e n w (red_iff_beta.mpr p)⟩

example {a b} (h : OneRedex.Normal a)
    (l : Below (Copies.stream a) b) (r : Below b (Copies.stream a)) : H (Copies.stream a) b :=
  (Copies.cofinal (normalCofinal frames h)).separate framesDown framesBounded l r

end Restrictions

section OrderedEvents
open RangeH.Marks.Clock

-- Positions count events from zero. At every chosen position
-- the two components compare separately before contraction.
example {x y} (l : Below x y) (r : Below y x) (e : ¬ H x y) :
    ∃ u v, BetaStar x u ∧ BetaStar y v ∧ Shape false u v ∧ ∀ k : Nat,
      ∃ a b, ∃ (p : Nat → Nat), ∃ s t : Nat → Tm,
        Inside u a ∧ Inside v b ∧ Shape false a b ∧ Below b a ∧ (¬ H a b) ∧
        Sol a ∧ Sol b ∧
        (∃ side : Bool, ∀ i j, i < j → j ≤ k+1 → if side then p i < p j else p j < p i) ∧
        (∀ i, i ≤ k+1 → Turns (p i) a (s i) ∧ Turns (p i) b (t i) ∧
          (∃ u, Turn (s i) u) ∧ (∃ v, Turn (t i) v)) ∧
        (∀ i, i ≤ k+1 → Shape false (s i) (t i)) ∧
        (∀ i j, i < j → j ≤ k+1 → ∃ f g u v,
          t i = ap f u ∧ s j = ap g v ∧ Below f g ∧ Below u v ∧ ¬ H f ident ∧ ¬ H g ident) ∧
        ∀ i j, i ≤ k+1 → j ≤ k+1 → ¬ H (s i) (t j) := by
  obtain ⟨_,_,u,v,w,h⟩ := strictSequencesOfBelow l r e
  refine ⟨_,_,red_iff_beta.mp u,red_iff_beta.mp v,w,fun k => ?_⟩
  obtain ⟨_,_,_,_,_,i,j,g,d,z,a,m,p,q⟩ := h k
  refine ⟨_,_,_,_,_,i,j,g,d,z,a,g.sol a,m.order,m.positions,m.shape,?_,fun _ _ => m.distinct z⟩
  intro i j l b
  obtain ⟨_,_,_,_,s,t,x,y⟩ := m.between a l b
  exact ⟨_,_,_,_,s,t,x,y,fun h => q.2 _ (Nat.le_trans (Nat.le_of_lt l) b) ⟨_,_,s,h⟩,
    fun h => p.2 _ b ⟨_,_,t,h⟩⟩

-- Any representative, including the original term of a fork.
example {x y a} (l : Below x y) (r : Below y x) (e : ¬ H x y) (h : H x a) (k : Nat) :
    ∃ t, ∃ (p : Nat → Nat), ∃ s : Nat → Tm, Inside a t ∧ Sol t ∧
      (∃ side : Bool, ∀ i j, i < j → j ≤ k+1 → if side then p i < p j else p j < p i) ∧
      (∀ i, i ≤ k+1 → Turns (p i) t (s i) ∧ ∃ u, Turn (s i) u) ∧
      (∀ i j, i < j → j ≤ k+1 → ∃ f u g v,
        s i = ap f u ∧ s j = ap g v ∧ Below f g ∧ Below u v) ∧
      ∀ i, i ≤ k+1 → ¬ ∃ f v, s i = ap f v ∧ H f ident := by
  obtain ⟨_,_,_,i,a,_,q,n⟩ := orderedRuns l r e h k
  exact ⟨_,_,_,i,a,q.order,q.source,q.ordered,n⟩

example {x u v} (h : ∃ k, ∀ t, Inside x t → Sol t → ∀ p s, ¬ ProperRun (k+1) t p s)
    (a : BetaStar x u) (b : BetaStar x v) (l : Shape false v u) :
    ∃ j, Shape true (passes j v) (passes j u) :=
  ChainBound.agree h (red_iff_beta.mpr a) (red_iff_beta.mpr b) l

example : ∃ x y, Closed x ∧ Closed y ∧ H x y ∧ ChainBound x ∧ (¬ ChainBound y) ∧
    ∀ n, ∃ t, Inside x t ∧ Sol t ∧ Turns n t ident :=
  ⟨_,_,Towers.closed true,Towers.closed false,Towers.same,Towers.bounded,Towers.unbounded,
    fun n => by obtain ⟨_,h,k,d⟩ := Towers.many true n; exact ⟨_,h,k,d.1⟩⟩

-- These selections occur on one nested path. Each new term itself
-- has an H-distinct partner and the conclusion can be iterated.
example {x y} (l : Below x y) (r : Below y x) (e : ¬ H x y) (d : Nat → Nat) :
    ∃ f : Nat → Tm, f 0 = x ∧
      (∀ i, ∃ z, Below (f i) z ∧ Below z (f i) ∧ ¬ H (f i) z) ∧
      ∀ i, ∃ n m u v p s, (Turns n (f i) u ∧ ∀ t, ¬ Turn u t) ∧
          Inside u (f (i+1)) ∧ (Turns m (f (i+1)) v ∧ ∀ t, ¬ Turn v t) ∧
          n + d i + 1 < m ∧ OrderedRun (n+d i+1) (f (i+1)) p s ∧
          ∀ j, j ≤ n+d i+1 → ¬ ∃ a b, s j = ap a b ∧ H a ident :=
  Tied.nested ⟨_,l,r,e⟩ d

example {x y} (l : Below x y) (r : Below y x) (e : ¬ H x y) :
    ∃ u v, BetaStar x u ∧ BetaStar y v ∧ ∀ d : Nat → Nat,
      ∃ f g : Nat → Tm, f 0 = u ∧ g 0 = v ∧
        (∀ i, Shape false (f i) (g i) ∧ Below (g i) (f i) ∧ ¬ H (f i) (g i)) ∧
        ∀ i, ∃ n a b p s t, Complete n (f i) a ∧ Complete n (g i) b ∧
          Inside a (f (i+1)) ∧ Inside b (g (i+1)) ∧
          Sequence (n+d i+1) (f (i+1)) (g (i+1)) p s t ∧
          ProperRun (n+d i+1) (f (i+1)) p s ∧ ProperRun (n+d i+1) (g (i+1)) p t := by
  obtain ⟨_,_,a,b,w⟩ := l.directed
  refine ⟨_,_,red_iff_beta.mp a,red_iff_beta.mp b,Pair.nested ?_⟩
  exact ⟨w,(Below.congr b.eqH a.eqH).mp r,fun h => e (a.eqH.trans (h.trans b.eqH.symm))⟩

end OrderedEvents

section OpenCalls
open RangeH.Marks.Clock

-- The test inspects the body with the innermost variable still free.
example {x y u v} (l : Shape false x y) (p : Rule.exposed.Path x u)
    (q : Rule.exposed.Path y v) (r : Shape false v u) :
    (∃ n, Shape true (passes n x) (passes n y)) ∧
    (∃ m, Shape true (passes m v) (passes m u)) :=
  Rule.exposedAgree l p q r

example {x y u v ps qs} (l : Shape false x y) (p : Serial x ps u) (q : Serial y qs v)
    (r : Shape false v u) (e : ¬ (Sync x y ∧ Sync v u)) :
    ∃ i, (i ∈ ps ∨ i ∈ qs) ∧ Sol (ap (lam i.body) i.arg) ∧
      (¬ Rule.Exposed i.body i.arg) ∧
      ∃ b a f d n, (∃ s, BetaStar (sub (up s) i.body) b ∧ BetaStar (sub s i.arg) a) ∧
        Sol (ap (lam b) a) ∧ (b = Tm.v 0 ∨ ∃ g c k, b = ap g c ∧ BetaStar g (lam k)) ∧
        inst b a = ap f d ∧ Calls n (ap f d) ∧ ¬ Calls (n+1) (ap (lam b) a) := by
  have k : ∃ i, (i ∈ ps ∨ i ∈ qs) ∧ ExceptionAt i := by
    rcases Disagree.exception ⟨l,p.red,q.red,r,e⟩ p q with ⟨_,i,j⟩|⟨_,i,j⟩
    · exact ⟨_,.inl i,j⟩
    exact ⟨_,.inr i,j⟩
  obtain ⟨_,i,j,a,_,_,_,_,_,⟨_,s,t⟩,d,h,z⟩ := k
  refine ⟨_,i,j,a,_,_,_,_,_,⟨_,red_iff_beta.mp s,red_iff_beta.mp t⟩,d,?_,z⟩
  rcases h with h|⟨_,_,_,rfl,h⟩
  · exact .inl h
  exact .inr ⟨_,_,_,rfl,red_iff_beta.mp h⟩

end OpenCalls

section Wrapped
open RangeH.Marks.Wrap

-- All terms here may have free variables.
example (x y) : (H (encode x) (encode y) ↔ H x y) ∧
    (Below (encode x) (encode y) ↔ Below x y) ∧
    (Shape false (encode x) (encode y) ↔ Shape false x y) :=
  ⟨Wrap.equality,Wrap.order,shapeIff⟩

example {x y} (p : BetaStar x y) : ∃ u, Grow (encode x) u ∧ Decor u y ∧
    Trim u (encode y) ∧ Par u (encode y) ∧ pass u = pass (encode y) := by
  obtain ⟨u,g,d⟩ := (start _).simulate (red_iff_beta.mpr p)
  exact ⟨u,g,d,d.trim,d.trim.par,d.trim.pass⟩

example {t u x y n} (d : Rep t x) (e : Rep u y) (h : Shape true (passes n t) (passes n u)) :
    Shape true (passes n x) (passes n y) := (d.passes n).reflect (e.passes n) h

example {s x y z} (p : Grow s x) (q : Grow s z)
    (i : Shape false x y) (j : Shape false y z) : H x y :=
  (p.agree q i j).2

example : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ s x y z, Closed s → Closed y → Grow s x → Grow s z →
      Shape false (pass x) y → Shape false y (pass z) → H (pass x) y :=
  nextFork

example {x y z w} (p : Grow x w) (q : Grow z w)
    (i : Shape false x y) (j : Shape false y z) : H x y :=
  (p.meet q i j).2

example : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ x y z t u, Closed x → Closed y → Closed z → Grow x t → Grow z u →
      pass t = pass u → Shape false x y → Shape false y z → H x y :=
  nextJoin

example (x y n) (e : Shape false x y) :
    Shape true (passes n (encode x)) (passes n (encode y)) ↔
      Shape true (passes n x) (passes n y) := aligned e n

example : ∃ x y, Closed x ∧ Closed y ∧ pass x = pass y ∧
    (¬ Shape false (pass (encode x)) (pass (encode y))) ∧
    passes 2 (encode x) = passes 2 (encode y) :=
  ⟨ident,lam (ap ident (v 0)),Wrap.lag⟩

end Wrapped

-- Independent branch choices. The two mixed cases are included.
example {x y t u} (l : Approx x y)
    (p : Clock.Rule.direct.Path x t ∨ Clock.Rule.exposed.Path x t)
    (q : Clock.Rule.direct.Path y u ∨ Clock.Rule.exposed.Path y u) (r : Approx u t) :
    Sync x y ∧ Sync u t :=
  Clock.Rule.Options.agree l p q r

example {x y t u z w} (l : Approx x y)
    (p : Clock.Rule.returns.Path x t) (q : Clock.Rule.returns.Path y u)
    (d : Clock.FinalRuns t u z w) (r : Approx w z) :
    Sync x y ∧ Sync w z :=
  d.agree l p q r

-- No assumptions about the marker beyond closedness, even for open inputs.
example {m x y} (c : Closed m) :
    (H (Thunk.encode m x) (Thunk.encode m y) ↔ H x y) ∧
    (Below (Thunk.encode m x) (Thunk.encode m y) ↔ Below x y) :=
  ⟨Thunk.equality c,Thunk.order c⟩

example {m} (c : Closed m) : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ x y z w, Closed x → Closed y → Closed z →
      (∃ t, Thunk.Make m x t ∧ Thunk.Trim m t w) →
      (∃ u, Thunk.Make m z u ∧ Thunk.Trim m u w) →
      Shape false x y → Shape false y z → H x y :=
  Thunk.joinCriterion c

-- Expand the local operator test. The position of the unmatched
-- tower can be on either arm. The two operators are tested at I.
example : (∀ a b, Below a b → Below b a → H a b) ↔
    ∀ g y h, ((∃ f x, g = ap f (lam (wk x))) ∧ (∃ f x, h = ap f (lam (wk x))) ∧
      Sol (ap g ident) ∧ ∃ a b,
        ((∃ f n, Clock.Rule.returns.Path f (Thunk.delay (Thunk.tower ident n (ap a ident))) ∧
            Clock.Rule.returns.Path f b) ∨
         (∃ f n, Clock.Rule.returns.Path f (Thunk.delay (Thunk.tower ident n (ap b ident))) ∧
            Clock.Rule.returns.Path f a)) ∧
        Thunk.Trim ident a g ∧ Thunk.Trim ident b h ∧ ¬ Approx a b ∧ ¬ Approx b a) →
      Approx g y → Approx y h → H (ap g ident) (ap y ident) :=
  Thunk.operatorCriterion

example : ∃ g y h, Thunk.Site g h ∧ Approx g y ∧ Approx y h ∧ ¬ Twin g y ∧ ¬ Twin y h ∧
    H (ap g ident) (ap y ident) :=
  Thunk.Sample.proper

section Middle
open RangeH.Marks.Clock

-- The centre has k selected calls on either side. Binder occurrence
-- is tested in the body exposed by head evaluation.
example {t u v k} (p : Below t u) (q : Below u t) (r : ¬ H t u) (e : H t v) (h : 0 < k) :
    ∃ w a s, Inside v w ∧ (∃ z, Below w z ∧ Below z w ∧ ¬ H w z) ∧
      (OrderedRun (k+k) w a s ∧ ∀ i, i ≤ k+k → ¬ IdentityCall (s i)) ∧
      ((∃ f x n b, s k = ap f x ∧ Turns n f (lam b) ∧ ∀ y, b ≠ wk y) ∨
       ∀ i, i ≤ k+k → ∃ f x g, s i = ap f x ∧ Turn f g) :=
  ((Tied.congr ⟨u,p,q,r⟩ e).active h)

example {x y} (p : Below x y) (q : Below y x)
    (h : ∃ k, 0 < k ∧ ∀ a, Inside x a → Sol a → ∀ i s, ¬ ActiveRun k a i s) :
    H x y := ActiveBound.separate h p q

example {x y k} (l : Approx x y) (r : Below y x) (e : ¬ H x y) (h : 0 < k) :
    ∃ a b p s t, Inside x a ∧ Inside y b ∧ (Approx a b ∧ Below b a ∧ ¬ H a b) ∧
      Sequence (k+k) a b p s t ∧ ActiveRun k a p s ∧ ProperRun (k+k) b p t :=
  Pair.active ⟨l,r,e⟩ h

example : ∃ x, Closed x ∧ ActiveBound x ∧ ¬ ChainBound x := Towers.stronger

-- Even the repeated pattern can hold in the absence of a tie.
example (b : Bool) (g : Nat → Nat) :
    ∃ x, Closed x ∧ ¬ ActiveBound x ∧ ¬ Tied x ∧
      ∃ f : Nat → Tm, f 0 = x ∧ (∀ i, Sol (f i)) ∧
        ∀ i, ∃ n u p s, Complete n (f i) u ∧ Inside u (f (i+1)) ∧
          ActiveRun (n + g i + 1) (f (i+1)) p s := by
  obtain ⟨c,a,t⟩ := Iteration.examples b
  exact ⟨_,c,a,t,Iteration.nested b g⟩

-- The depth d is common to all k+1 positions in comparison order.
-- The centre cannot return a fresh variable at a proper occurrence.
example {t u v k} (p : Below t u) (q : Below u t) (r : ¬ H t u) (e : H t v) (h : 0 < k) :
    ∃ w a s, Inside v w ∧ (∃ z, Below w z ∧ Below z w ∧ ¬ H w z) ∧ ActiveRun k w a s ∧
      (∃ d, ∃ z : Nat → Tm, (∀ i, i ≤ k → During d (s (k+i)) (z i) ∧
        ∃ f x, z i = ap f x ∧ ¬ H f ident ∧
          ¬ ∃ n, Twin (passes n (ap f bot)) (passes n (ap f x))) ∧
        ∀ i, i < k → Parts (z i) (z (i+1))) ∧
      ∀ b, Approx (s k) b → ¬ ∃ x y, Hole.Mask x 0 b y ∧ y ≠ Tm.v 0 ∧ Red y (Tm.v 0) :=
  (Tied.congr ⟨u,p,q,r⟩ e).demand h

example {x y k} (l : Approx x y) (r : Below y x) (e : ¬ H x y) (h : 0 < k) :
    ∃ a b p s t, Inside x a ∧ Inside y b ∧ (Approx a b ∧ Below b a ∧ ¬ H a b) ∧
      Sequence (k+k) a b p s t ∧ ActiveRun k a p s ∧ ProperRun (k+k) b p t ∧
      (∃ d z w, DemandRow k d s z ∧ DemandRow k d t w ∧
        (∀ i, i ≤ k → Approx (z i) (w i) ∧ Parts (z i) (w i)) ∧
        ∀ i, i < k → Parts (w i) (z (i+1))) ∧ Hole.NoReturn (s k) :=
  Pair.demand ⟨l,r,e⟩ h

example {x y} (p : Below x y) (q : Below y x)
    (h : ∃ k, 0 < k ∧ ∀ a, Inside x a → Sol a → ∀ i s, ¬ DemandRun k a i s) :
    H x y := DemandBound.separate h p q

example (b : Bool) : DemandBound (Iteration.call (some b) 0) ∧
    ¬ ActiveBound (Iteration.call (some b) 0) := ⟨Iteration.demandBound b,Iteration.noBound b⟩

example (g : Nat → Nat) : ∃ x, Closed x ∧ ¬ Tied x ∧ ¬ DemandBound x ∧
    ∃ f : Nat → Tm, f 0 = x ∧ (∀ i, Sol (f i)) ∧
      ∀ i, ∃ n u p s, Complete n (f i) u ∧ Inside u (f (i+1)) ∧
        DemandSelection (n + g i + 1) (f (i+1)) (f (i+1)) p s s := by
  obtain ⟨f,e,w,k⟩ := EtaRows.nested g
  refine ⟨_,EtaRows.callClosed 0,EtaRows.noTie,EtaRows.noBound,f,e,w,?_⟩
  intro i
  obtain ⟨_,_,_,h,ins,r,l⟩ := k i
  exact ⟨_,_,_,_,h,ins,by rw [r]; exact EtaRows.repeated l⟩

-- A later neighbour can be on either side of the centre.
example {x y k} (p : Below x y) (q : Below y x) (e : ¬ H x y) (h : 0 < k) :
    ∃ a r s i j, Inside x a ∧ Tied a ∧ DemandRun k a r s ∧
      (i = k ∧ j = i+1 ∨ i+1 = k ∧ j = i) ∧ r k < r j ∧
      (Forwards (r j-r k) (s k) →
        ∃ u, Below (operatorOf (s i)) u ∧ Below u (operatorOf (s (i+1))) ∧
          ¬ H (operatorOf (s i)) u) ∧
      (Unshared (r j-r k) (s k) → Tied (operatorOf (s k))) := by
  obtain ⟨_,_,_,i,t,w⟩ := Tied.forward ⟨_,p,q,e⟩ h
  obtain ⟨_,_,b⟩ := w.1.1.1.1.neighbour h
  exact ⟨_,_,_,_,_,i,t,w.1,b.2.1,b.2.2,w.different b,w.transfer b⟩

example {x y k} (l : Approx x y) (r : Below y x) (e : ¬ H x y) (h : 0 < k) :
    ∃ a b p s t i j, Inside x a ∧ Inside y b ∧ Pair a b ∧ DemandSelection k a b p s t ∧
      Neighbour k p i j ∧ (Forwards (p j-p k) (s k) →
        ¬ H (operatorOf (s k)) (operatorOf (t k)) ∧
        ((i = k ∧ Unshared (p j-p k) (s k) ∨ i+1 = k ∧ Unshared (p j-p k) (t k)) →
          Pair (operatorOf (s k)) (operatorOf (t k)))) := by
  obtain ⟨_,_,_,_,_,f,g,z,d,w⟩ := Pair.forward ⟨l,r,e⟩ h
  obtain ⟨_,_,b⟩ := d.2.1.1.1.neighbour h
  exact ⟨_,_,_,_,_,_,_,f,g,z,d,b,fun u =>
    ⟨w _ _ b.1 b.2.1 b.2.2 u,w.pair b d.1 z.live u⟩⟩

example {x y} (p : Below x y) (q : Below y x) (h : ForwardBound x) :
    H x y := h.separate p q

example : ForwardBound (EtaRows.call 0) ∧ ¬ DemandBound (EtaRows.call 0) :=
  ⟨EtaRows.forwardBound,EtaRows.noBound⟩

example : ∃ f g, Turn (ap f ident) (ap g ident) ∧ Forwards 1 (ap f ident) ∧
    Below g f ∧ ¬ Below f g ∧ Required (ap f ident) ∧ Required (ap g ident) :=
  ⟨_,_,Shared.step,Shared.passesOn,Shared.lower,Shared.strict,Shared.required⟩

-- Chronological tests include both ends of the comparison.
example {x y k} (p : Below x y) (q : Below y x) (e : ¬ H x y) (h : 0 < k) :
    ∃ a r s l i j, Inside x a ∧ Tied a ∧ ProperRun k a r s ∧ (l = 0 ∨ l = k) ∧
      (∀ t, t ≤ k → t ≠ l → r l < r t) ∧ NextEdge k l r i j ∧
      (Sends (r j-r l) (s l) →
        ∃ u, Below (operatorOf (s i)) u ∧ Below u (operatorOf (s (i+1))) ∧
          ¬ H (operatorOf (s i)) u) ∧
      (SeparateReturn (r j-r l) (s l) → Tied (operatorOf (s l))) ∧
      (Unshared (r j-r l) (s l) → ¬ ∃ b u, s l = ap (lam b) u) := by
  obtain ⟨_,_,_,_,a,t,w⟩ := Tied.sent ⟨_,p,q,e⟩ h
  obtain ⟨_,_,b⟩ := w.1.nextEdge h
  exact ⟨_,_,_,_,_,_,a,t,w.2.1,w.1.1,w.1.2,b,w.different b,w.transfer b,w.notDirect b⟩

example {x y k} (p : Approx x y) (q : Below y x) (e : ¬ H x y) (h : 0 < k) :
    ∃ a b r s t l i j, Inside x a ∧ Inside y b ∧ Pair a b ∧ SentSelection k l a b r s t ∧
      NextEdge k l r i j ∧ (Sends (r j-r l) (s l) →
        ¬ H (operatorOf (s l)) (operatorOf (t l)) ∧
        ((i = l ∧ SeparateReturn (r j-r l) (s l) ∨ i+1 = l ∧ SeparateReturn (r j-r l) (t l)) →
          Pair (operatorOf (s l)) (operatorOf (t l)))) ∧
      (DirectCall (s l) →
        ¬ (i = l ∧ Unshared (r j-r l) (s l) ∨ i+1 = l ∧ Unshared (r j-r l) (t l))) := by
  obtain ⟨_,_,_,_,_,_,f,g,z,d,w⟩ := Pair.sent ⟨p,q,e⟩ h
  obtain ⟨_,_,b⟩ := d.2.1.nextEdge h
  have u := w _ _ b.1 b.2.1 b.2.2
  exact ⟨_,_,_,_,_,_,_,_,f,g,z,d,b,fun v => ⟨u.1 v,w.pair b d.1 z.live v⟩,u.2⟩

example (g : Nat → Nat) : ∃ x, Closed x ∧ SentBound x ∧ ¬ ForwardBound x ∧ ¬ Tied x ∧
    ∃ f : Nat → Tm, f 0 = x ∧ (∀ i, Sol (f i)) ∧
      ∀ i, ∃ n u p s, Complete n (f i) u ∧ Inside u (f (i+1)) ∧
        ForwardRun (n + g i + 1) (f (i+1)) p s :=
  ⟨_,PaddedRows.callClosed 0,PaddedRows.sentBound,PaddedRows.noBound,
    fun ⟨_,p,q,d⟩ => d (PaddedRows.sentBound.separate p q),PaddedRows.nested g⟩

example : ∃ x y, Closed x ∧ Closed y ∧ Red x y ∧ ¬ ForwardBound x ∧ ForwardBound y :=
  ⟨_,_,PaddedRows.callClosed 0,EtaRows.callClosed 0,PaddedRows.callRed 0,
    PaddedRows.noBound,EtaRows.forwardBound⟩

-- Keep the intermediate call before identifying mutually comparable values.
example : AntisymmetricH ↔
    ∀ x y z a b n, Sol x → Sol y → (∃ u, Turn x u) → (∃ u, Turn y u) →
      (∃ u, Turn z u) → 0 < n → (Turns n x y ∨ Turns n y x) →
      Red x b → Separate Red x b → Red y a → Separate Red y a →
      Approx b z → Approx z a → H x z := callIntervalCriterion

example {x y k} (p : Below x y) (q : Below y x) (e : ¬ H x y) (n : 0 < k) :
    ∃ u r s l, Inside x u ∧ Tied u ∧ PureRun k l u r s ∧
      (∃ (t : Tm) (f : Nat → Nat), ¬ H u t ∧
        (∀ i j, i < k → j < k → (f i < f j ↔ r i < r j)) ∧
        ∀ i, i < k → f i ≤ r i ∧ f i ≤ r (i+1) ∧
          ∃ z, Turns (f i) t z ∧ (∃ a, Turn z a) ∧ Bridge (s i) z (s (i+1))) ∧
      (∀ i, i < k → ¬ FlatParts (s i) (s (i+1))) ∧
      ∀ i j, NextEdge k l r i j → PureSend (r j-r l) (s l) →
        (∀ a, a ≤ k → Inner (s a)) ∧ ∃ d z, 0 < d ∧ RowFrom l (k-l) d s z := by
  obtain ⟨_,_,_,_,i,t,d,w⟩ := Tied.crosses ⟨_,p,q,e⟩ n
  refine ⟨_,_,_,_,i,t,w,d,fun _ h => d.changes w.2.1.1 h,?_⟩
  intro _ _ b h
  obtain ⟨r,_,_,_,pos,a,_⟩ := w.deeper b h
  exact ⟨fun _ i => (r _ i).1,_,_,pos,a⟩

example {x y k} (p : Approx x y) (q : Below y x) (e : ¬ H x y) (h : 0 < k) :
    ∃ a b r s t l, Inside x a ∧ Inside y b ∧ Pair a b ∧ SentSelection k l a b r s t ∧
      ∀ i j, NextEdge k l r i j →
        (i = l ∧ PureSend (r j-r l) (s l) ∨ i+1 = l ∧ PureSend (r j-r l) (t l)) →
          Deeper k l s t := by
  obtain ⟨_,_,_,_,_,_,f,g,z,d,w⟩ := Pair.pure ⟨p,q,e⟩ h
  exact ⟨_,_,_,_,_,_,f,g,z,d,fun _ _ b => (w _ _ b.1 b.2.1 b.2.2).2⟩

example {x k} (n : 0 < k) : HasSent k x ↔ HasPure k x := sameLength n

example : PureBound (EtaRows.call 0) ∧ PureBound (PaddedRows.call 0) :=
  ⟨EtaRows.pureBound,PaddedRows.pureBound⟩

example : ∃ x y, Closed x ∧ Red x y ∧ ¬ PureBound x ∧ PureBound y :=
  ⟨_,_,RepackedRows.changes⟩

example : ∃ x, Closed x ∧ ¬ Tied x ∧ ∀ y, Red x y →
    (¬ PureBound y) ∧ (¬ SentBound y) ∧ ¬ OneRedex.Normal y :=
  ⟨_,RepackedRows.persistentExample⟩

-- At gap one the nonidentity and syntactic normality conditions matter.
example {f g a b u v z}
    (p : OneRedex.Normal f) (q : OneRedex.Normal g) (e : ¬ H f ident) (e' : ¬ H g ident)
    (i : ∃ t, Turn (ap f a) t) (j : ∃ t, Turn (ap g b) t)
    (d : Turn (ap f a) (ap g b) ∨ Turn (ap g b) (ap f a))
    (r : Red (ap f a) v) (s : Separate Red (ap f a) v)
    (t : Red (ap g b) u) (w : Separate Red (ap g b) u)
    (l : Approx v z) (k : Approx z u) : Twin v z :=
  adjacentNormal p q e e' i j d r s t w l k

example (fwd : Bool) : AntisymmetricH ↔
    ∀ a b z l r, Closed a → Closed b → Closed z →
      Sol (ap FixedOperator.D a) → Sol (ap FixedOperator.D b) → Sol (ap FixedOperator.D z) →
      (if fwd then Turns 2 (ap FixedOperator.D a) (ap FixedOperator.D b)
       else Turns 2 (ap FixedOperator.D b) (ap FixedOperator.D a)) →
      Red a l → Red b r → Approx l z → Approx z r → H (ap FixedOperator.D a) (ap FixedOperator.D z) :=
  FixedOperator.criterion fwd

open RepackedRows in
example : ¬ AntisymmetricH ↔
    ∃ x t, Closed x ∧ Closed t ∧ Sol x ∧ ∀ n, Repeats (n+1) x t :=
  uniform

open RepackedRows in
example {n x t} (r : Repeats n x t) :
    Crosses n (inputRow n x) id (point n x) ∧
    Crosses n (inputRow n x) (fun i => n-i) (fun i => point n x (n-i)) ∧
    ∀ i, HasNormal (operatorOf (point n x i)) :=
  ⟨r.forward,r.backward,pointNormal n x⟩

example {f g a b u v} (p : OneRedex.Normal f) (q : OneRedex.Normal g) (e : ¬ H f ident)
    (h : Turn (ap f a) (ap g b)) (d : ∃ z, Turn (ap g b) z) (s : Sol (ap f a))
    (r : Separate Red (ap f a) v) (t : Red (ap g b) u)
    (l : Approx v u ∨ Approx u v) : False :=
  adjacentImpossible p q e h d s r t l

open RepackedRows in
example {n} (pos : 0 < n) (x : Tm) : Tied x ↔ ∃ t, Repeats n x t :=
  localCriterion pos x

open DoubleRows in
example {n i} (h : i < n) (x) :
    Turns (2*i) (call n x) (atCall n x i) ∧ Turns 2 (atCall n x i) (atCall n x (i+1)) ∧
    Required (atCall n x i) ∧ ¬ Sends 2 (atCall n x i) :=
  ⟨visit (Nat.le_of_lt h) x,nextCall h x,requiredCall ..,FixedOperator.noSend _⟩

open DoubleRows in
example {n} (pos : 0 < n) (x) : Tied x ↔ ∃ t, Both n x t := atInput pos x

open DoubleRows in
example : ¬ AntisymmetricH ↔ ∃ x t, Closed x ∧ Closed t ∧ ∀ n, Both (n+1) x t :=
  allLengths

end Middle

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
#print axioms RangeH.Marks.Mutual.congr
#print axioms RangeH.Marks.fiveCover
#print axioms RangeH.Marks.fiveShape
#print axioms RangeH.Marks.fiveAntisymmetric
#print axioms RangeH.Marks.sixShape
#print axioms RangeH.Marks.tiedMeetExamples
#print axioms RangeH.Marks.tiedMeetSpectrum
#print axioms RangeH.Marks.containsFive
#print axioms RangeH.Marks.doubledNonleast
#print axioms RangeH.Marks.Alternates.pending
#print axioms RangeH.Marks.twinInterval
#print axioms RangeH.Marks.passesApprox
#print axioms RangeH.Marks.passesSum
#print axioms RangeH.Marks.repeatInterval
#print axioms RangeH.Marks.intervalRate
#print axioms RangeH.Marks.passCriterion
#print axioms RangeH.Marks.pendingLinear
#print axioms RangeH.Marks.sublinearCriterion
#print axioms RangeH.Marks.Rounds.red
#print axioms RangeH.Marks.Rounds.trans
#print axioms RangeH.Marks.Rounds.develop
#print axioms RangeH.Marks.Rounds.complement
#print axioms RangeH.Marks.Rounds.cofinal
#print axioms RangeH.Marks.Rounds.left
#print axioms RangeH.Marks.Rounds.right
#print axioms RangeH.Marks.timedCriterion
#print axioms RangeH.Marks.Timed.trans
#print axioms RangeH.Marks.balanced
#print axioms RangeH.Marks.Timed.iterate
#print axioms RangeH.Marks.savingCriterion
#print axioms RangeH.Marks.passRounds
#print axioms RangeH.Marks.timedTwin
#print axioms RangeH.Marks.Return.develop
#print axioms RangeH.Marks.Timed.complement
#print axioms RangeH.Marks.Dual.complement
#print axioms RangeH.Marks.Return.twin
#print axioms RangeH.Marks.shortReturn
#print axioms RangeH.Marks.zeroReturn
#print axioms RangeH.Marks.Tight.disagree
#print axioms RangeH.Marks.tightCriterion
#print axioms RangeH.Marks.forgetTwin
#print axioms RangeH.Marks.twinBetween
#print axioms RangeH.Marks.Return.early
#print axioms RangeH.Marks.Return.initial
#print axioms RangeH.Marks.Return.one
#print axioms RangeH.Marks.valleyReturns
#print axioms RangeH.Marks.shortcut
#print axioms RangeH.Marks.delayedPeak
#print axioms RangeH.Marks.delayedShortcut
#print axioms RangeH.Marks.bounded
#print axioms RangeH.Marks.bodyBelow
#print axioms RangeH.Marks.variableIndivisible
#print axioms RangeH.Marks.lambdaIndivisible
#print axioms RangeH.Marks.holeIndivisible
#print axioms RangeH.Marks.undoRen
#print axioms RangeH.Marks.liftPruning
#print axioms RangeH.Marks.Transport.eqH
#print axioms RangeH.Marks.Transport.prune
#print axioms RangeH.Marks.Transport.interval
#print axioms RangeH.Marks.transportPeak
#print axioms RangeH.Marks.Liftable.refl
#print axioms RangeH.Marks.Liftable.abs
#print axioms RangeH.Marks.Liftable.app
#print axioms RangeH.Marks.Liftable.prune
#print axioms RangeH.Marks.Liftable.trans
#print axioms RangeH.Marks.Liftable.below
#print axioms RangeH.Marks.Liftable.antisymm
#print axioms RangeH.Marks.liftCertificate
#print axioms RangeH.Marks.duplicateRed
#print axioms RangeH.Marks.sharedPruning
#print axioms RangeH.Marks.boxApprox
#print axioms RangeH.Marks.necessaryForCopy
#print axioms RangeH.Marks.copyCriterion
#print axioms RangeH.Marks.copyGap
#print axioms RangeH.Marks.Factor.eqH
#print axioms RangeH.Marks.Factor.beta
#print axioms RangeH.Marks.Factor.ofRed
#print axioms RangeH.Marks.Slot.compose
#print axioms RangeH.Marks.Slot.transport
#print axioms RangeH.Marks.Slot.eqH
#print axioms RangeH.Marks.Slot.approx
#print axioms RangeH.Marks.Protected.pull
#print axioms RangeH.Marks.protectedPruning
#print axioms RangeH.Marks.Factor.preserve
#print axioms RangeH.Marks.protectionCriterion
#print axioms RangeH.Marks.Protected.abs
#print axioms RangeH.Marks.mixedCriterion
#print axioms RangeH.Marks.structuralLift
#print axioms RangeH.Marks.liftInterval
#print axioms RangeH.Marks.liftRate
#print axioms RangeH.Marks.mergeExists
#print axioms RangeH.Marks.minimalFailure
#print axioms RangeH.Marks.Boundary.congr
#print axioms RangeH.Marks.Boundary.abs
#print axioms RangeH.Marks.Slot.twin
#print axioms RangeH.Marks.boundaryCriterion
#print axioms RangeH.Marks.sharedShape
#print axioms RangeH.Marks.commonExists
#print axioms RangeH.Marks.jointLower
#print axioms RangeH.Marks.jointPasses
#print axioms RangeH.Marks.Common.passes
#print axioms RangeH.Marks.reciprocal
#print axioms RangeH.Marks.twinPasses
#print axioms RangeH.Marks.Sync.trans
#print axioms RangeH.Marks.Sync.eqH
#print axioms RangeH.Marks.Sync.interval
#print axioms RangeH.Marks.commonStage
#print axioms RangeH.Marks.Common.sync
#print axioms RangeH.Marks.Common.eqH
#print axioms RangeH.Marks.pruningMinimum
#print axioms RangeH.Marks.supportExists
#print axioms RangeH.Marks.Support.mono
#print axioms RangeH.Marks.Support.unique
#print axioms RangeH.Marks.Support.test
#print axioms RangeH.Marks.Support.fixed
#print axioms RangeH.Marks.Support.minimal
#print axioms RangeH.Marks.supportCriterion
#print axioms RangeH.Marks.Paired.par
#print axioms RangeH.Marks.Paired.shape
#print axioms RangeH.Marks.Paired.mapRen
#print axioms RangeH.Marks.Paired.mapSub
#print axioms RangeH.Marks.Paired.plug
#print axioms RangeH.Marks.Paired.finish
#print axioms RangeH.Marks.Paired.passes
#print axioms RangeH.Marks.Paired.twin
#print axioms RangeH.Marks.Paired.sync
#print axioms RangeH.Marks.pairRefl
#print axioms RangeH.Marks.pairDevelop
#print axioms RangeH.Marks.Sync.context
#print axioms RangeH.Marks.Sync.abs
#print axioms RangeH.Marks.Sync.app
#print axioms RangeH.Marks.Sync.subst
#print axioms RangeH.Marks.Support.parts
#print axioms RangeH.Marks.Selection.par
#print axioms RangeH.Marks.selected
#print axioms RangeH.Marks.Selection.pair
#print axioms RangeH.Marks.Selection.joint
#print axioms RangeH.Marks.planRed
#print axioms RangeH.Marks.redPlan
#print axioms RangeH.Marks.planApprox
#print axioms RangeH.Marks.planSync
#print axioms RangeH.Marks.planCommon
#print axioms RangeH.Marks.supportSync
#print axioms RangeH.Marks.Support.reduce
#print axioms RangeH.Marks.supportEmbedding
#print axioms RangeH.Marks.Slot.sync
#print axioms RangeH.Marks.Support.hole
#print axioms RangeH.Marks.Support.boxParts
#print axioms RangeH.Marks.Merge.support
#print axioms RangeH.Marks.Boundary.support
#print axioms RangeH.Marks.copySupport
#print axioms RangeH.Marks.Climb.bound
#print axioms RangeH.Marks.Climb.support
#print axioms RangeH.Marks.Climb.above
#print axioms RangeH.Marks.Climb.plan
#print axioms RangeH.Marks.climbMax
#print axioms RangeH.Marks.heightSpec
#print axioms RangeH.Marks.heightBound
#print axioms RangeH.Marks.heightMono
#print axioms RangeH.Marks.heightRed
#print axioms RangeH.Marks.Support.height
#print axioms RangeH.Marks.heightGain
#print axioms RangeH.Marks.heightCriterion
#print axioms RangeH.Marks.heightShift
#print axioms RangeH.Marks.heightRate
#print axioms RangeH.Marks.syncRate
#print axioms RangeH.Marks.demandApprox
#print axioms RangeH.Marks.demandSteps
#print axioms RangeH.Marks.demandBelow
#print axioms RangeH.Marks.demandExists
#print axioms RangeH.Marks.Demand.mono
#print axioms RangeH.Marks.Demand.matching
#print axioms RangeH.Marks.Demand.support
#print axioms RangeH.Marks.passesMono
#print axioms RangeH.Marks.Register.hideClosed
#print axioms RangeH.Marks.Register.start
#print axioms RangeH.Marks.Register.unfold
#print axioms RangeH.Marks.Register.develop
#print axioms RangeH.Marks.Register.reflect
#print axioms RangeH.Marks.Register.equal
#print axioms RangeH.Marks.Register.order
#print axioms RangeH.Marks.Register.shape
#print axioms RangeH.Marks.Register.passRen
#print axioms RangeH.Marks.Register.stages
#print axioms RangeH.Marks.Register.sync
#print axioms RangeH.Marks.Register.passSub
#print axioms RangeH.Marks.Register.head
#print axioms RangeH.Marks.Register.template
#print axioms RangeH.Marks.Register.demands
#print axioms RangeH.Marks.Register.gap
#print axioms RangeH.Marks.Register.cone
#print axioms RangeH.Marks.Register.criterion
#print axioms RangeH.Marks.OneRedex.codeClosed
#print axioms RangeH.Marks.OneRedex.sourceClosed
#print axioms RangeH.Marks.OneRedex.codeNormal
#print axioms RangeH.Marks.OneRedex.driverNormal
#print axioms RangeH.Marks.OneRedex.step
#print axioms RangeH.Marks.OneRedex.run
#print axioms RangeH.Marks.OneRedex.check
#print axioms RangeH.Marks.OneRedex.executes
#print axioms RangeH.Marks.OneRedex.represents
#print axioms RangeH.Marks.OneRedex.checkExact
#print axioms RangeH.Marks.OneRedex.rigid
#print axioms RangeH.Marks.OneRedex.safe
#print axioms RangeH.Marks.OneRedex.punctureClosed
#print axioms RangeH.Marks.OneRedex.mixedClosed
#print axioms RangeH.Marks.OneRedex.punctureApprox
#print axioms RangeH.Marks.OneRedex.mixedApprox
#print axioms RangeH.Marks.OneRedex.punctureRun
#print axioms RangeH.Marks.OneRedex.mixedRun
#print axioms RangeH.Marks.OneRedex.topRun
#print axioms RangeH.Marks.OneRedex.testSeparates
#print axioms RangeH.Marks.OneRedex.criterion
#print axioms RangeH.Marks.OneRedex.protection
#print axioms RangeH.Marks.OneRedex.twoPrunings
#print axioms RangeH.Marks.OneRedex.lowerPrunings
#print axioms RangeH.Marks.OneRedex.simpleCriterion
#print axioms RangeH.Marks.OneRedex.twoCriterion
#print axioms RangeH.Marks.OneRedex.reindexRun
#print axioms RangeH.Marks.OneRedex.reindexExact
#print axioms RangeH.Marks.OneRedex.probeCriterion
#print axioms RangeH.Marks.OneRedex.simpleVar
#print axioms RangeH.Marks.OneRedex.simpleAbs
#print axioms RangeH.Marks.OneRedex.simpleI
#print axioms RangeH.Marks.OneRedex.simplePrunings
#print axioms RangeH.Marks.OneRedex.probePrunings
#print axioms RangeH.Marks.Clock.rawMark
#print axioms RangeH.Marks.Clock.rawFire
#print axioms RangeH.Marks.Clock.fillFire
#print axioms RangeH.Marks.Clock.liftFire
#print axioms RangeH.Marks.Clock.Safe.subst
#print axioms RangeH.Marks.Clock.Ready.app
#print axioms RangeH.Marks.Clock.safeAll
#print axioms RangeH.Marks.Clock.Pop.unique
#print axioms RangeH.Marks.Clock.Pop.red
#print axioms RangeH.Marks.Clock.Pop.bounds
#print axioms RangeH.Marks.Clock.Pop.path
#print axioms RangeH.Marks.Clock.P.raw
#print axioms RangeH.Marks.Clock.P.label
#print axioms RangeH.Marks.Clock.Flow.raw
#print axioms RangeH.Marks.Clock.Flow.label
#print axioms RangeH.Marks.Clock.Pop.keep
#print axioms RangeH.Marks.Clock.Flow.project
#print axioms RangeH.Marks.Clock.Spine.noOuter
#print axioms RangeH.Marks.Clock.Spine.flow
#print axioms RangeH.Marks.Clock.Flow.spine
#print axioms RangeH.Marks.Clock.runExists
#print axioms RangeH.Marks.Clock.stableEq
#print axioms RangeH.Marks.Clock.skewStable
#print axioms RangeH.Marks.Clock.Link.raw
#print axioms RangeH.Marks.Clock.linkMark
#print axioms RangeH.Marks.Clock.Link.pop
#print axioms RangeH.Marks.Clock.Link.run
#print axioms RangeH.Marks.Clock.Link.equalRun
#print axioms RangeH.Marks.Clock.Flow.plain
#print axioms RangeH.Marks.Clock.linkPlain
#print axioms RangeH.Marks.Clock.Run.unique
#print axioms RangeH.Marks.Clock.Flow.thin
#print axioms RangeH.Marks.Clock.aligned
#print axioms RangeH.Marks.Clock.sameBefore
#print axioms RangeH.Marks.Clock.Prefix.red
#print axioms RangeH.Marks.Clock.Prefix.path
#print axioms RangeH.Marks.Clock.Prefix.link
#print axioms RangeH.Marks.Clock.Flow.cut
#print axioms RangeH.Marks.Clock.Pop.turn
#print axioms RangeH.Marks.Clock.Run.turns
#print axioms RangeH.Marks.Clock.Prefix.inside
#print axioms RangeH.Marks.Clock.Prefix.undo
#print axioms RangeH.Marks.Clock.Return.reverse
#print axioms RangeH.Marks.Clock.Defect.live
#print axioms RangeH.Marks.Clock.Defect.descend
#print axioms RangeH.Marks.Clock.compatible
#print axioms RangeH.Marks.Clock.Defect.long
#print axioms RangeH.Marks.Clock.plainReturn
#print axioms RangeH.Marks.Clock.unboundedTurns
#print axioms RangeH.Marks.Clock.strictTurns
#print axioms RangeH.Marks.Clock.strictWitness
#print axioms RangeH.Marks.Clock.boundedTurns
#print axioms RangeH.Marks.Clock.Core.subst
#print axioms RangeH.Marks.Clock.Core.red
#print axioms RangeH.Marks.Clock.Turn.red
#print axioms RangeH.Marks.Clock.Core.stop
#print axioms RangeH.Marks.Clock.Core.inside
#print axioms RangeH.Marks.Clock.Core.one
#print axioms RangeH.Marks.Clock.Core.separates
#print axioms RangeH.Marks.Clock.closeOne
#print axioms RangeH.Marks.Clock.Growing.closed
#print axioms RangeH.Marks.Clock.Growing.separates
#print axioms RangeH.Marks.Clock.Growing.develops
#print axioms RangeH.Marks.Clock.Growing.permanent
#print axioms RangeH.Marks.Clock.tickHigh
#print axioms RangeH.Marks.Clock.autoEq
#print axioms RangeH.Marks.Clock.autoSkew
#print axioms RangeH.Marks.Clock.Plain.static
#print axioms RangeH.Marks.Clock.Link.widen
#print axioms RangeH.Marks.Clock.Prefix.undoWith
#print axioms RangeH.Marks.Clock.compatibleEnd
#print axioms RangeH.Marks.Clock.Colour.rawWrite
#print axioms RangeH.Marks.Clock.Colour.Pure.zero
#print axioms RangeH.Marks.Clock.Colour.Pure.unit
#print axioms RangeH.Marks.Clock.Colour.Pure.join
#print axioms RangeH.Marks.Clock.Colour.Pure.tick
#print axioms RangeH.Marks.Clock.Colour.Tracks.start
#print axioms RangeH.Marks.Clock.Colour.Tracks.raw
#print axioms RangeH.Marks.Clock.Colour.Tracks.raise
#print axioms RangeH.Marks.Clock.Colour.Hot.raise
#print axioms RangeH.Marks.Clock.Colour.hotRight
#print axioms RangeH.Marks.Clock.Colour.Hot.lift
#print axioms RangeH.Marks.Clock.Colour.Tracks.lift
#print axioms RangeH.Marks.Clock.Colour.Tracks.fire
#print axioms RangeH.Marks.Clock.Colour.Step.track
#print axioms RangeH.Marks.Clock.Colour.Steps.track
#print axioms RangeH.Marks.Clock.Colour.Related.initial
#print axioms RangeH.Marks.Clock.Colour.Related.final
#print axioms RangeH.Marks.Clock.Colour.compatibleColour
#print axioms RangeH.Marks.Clock.Colour.rawPaint
#print axioms RangeH.Marks.Clock.Colour.Initial.paint
#print axioms RangeH.Marks.Clock.Colour.Step.map
#print axioms RangeH.Marks.Clock.Colour.Steps.map
#print axioms RangeH.Marks.Clock.Colour.Match.map
#print axioms RangeH.Marks.Clock.Colour.cutCriterion
#print axioms RangeH.Marks.Clock.Colour.cutSync
#print axioms RangeH.Marks.Clock.Colour.clash
#print axioms RangeH.Marks.Clock.Colour.strictClash
#print axioms RangeH.Marks.Clock.Colour.rawRename
#print axioms RangeH.Marks.Clock.Colour.rawSubst
#print axioms RangeH.Marks.Clock.Colour.rawInsert
#print axioms RangeH.Marks.Clock.Colour.Step.raw
#print axioms RangeH.Marks.Clock.Colour.Steps.raw
#print axioms RangeH.Marks.Clock.Colour.labelSteps
#print axioms RangeH.Marks.Clock.Colour.Site.live
#print axioms RangeH.Marks.Clock.Colour.Match.edge
#print axioms RangeH.Marks.Clock.Colour.matchOfEdges
#print axioms RangeH.Marks.Clock.Colour.matchExact
#print axioms RangeH.Marks.Clock.Colour.Match.raw
#print axioms RangeH.Marks.Clock.Colour.Match.self
#print axioms RangeH.Marks.Clock.Colour.edgeCriterion
#print axioms RangeH.Marks.Clock.Colour.returnPath
#print axioms RangeH.Marks.Clock.Colour.intervalPath
#print axioms RangeH.Marks.Clock.Colour.strictIntervalPath
#print axioms RangeH.Marks.Clock.Colour.named
#print axioms RangeH.Marks.Clock.Colour.matchNamed
#print axioms RangeH.Marks.Clock.Colour.Step.refl
#print axioms RangeH.Marks.Clock.Colour.Ladder.fork
#print axioms RangeH.Marks.Clock.Colour.Ladder.endpoints
#print axioms RangeH.Marks.Clock.Colour.Ladder.afterOne
#print axioms RangeH.Marks.Clock.Colour.Ladder.distinct
#print axioms RangeH.Marks.Clock.Colour.Ladder.forward
#print axioms RangeH.Marks.Clock.Colour.Ladder.Walk.length
#print axioms RangeH.Marks.Clock.Colour.Ladder.exactLength
#print axioms RangeH.Marks.Clock.Turn.unique
#print axioms RangeH.Marks.Clock.Turn.label
#print axioms RangeH.Marks.Clock.Turn.matching
#print axioms RangeH.Marks.Clock.Turns.red
#print axioms RangeH.Marks.Clock.Complete.unique
#print axioms RangeH.Marks.Clock.completeExists
#print axioms RangeH.Marks.Clock.Complete.matching
#print axioms RangeH.Marks.Clock.Complete.transport
#print axioms RangeH.Marks.Clock.Complete.project
#print axioms RangeH.Marks.Clock.Outside.zero
#print axioms RangeH.Marks.Clock.Outside.weaken
#print axioms RangeH.Marks.Clock.Outside.wk
#print axioms RangeH.Marks.Clock.Outside.subst
#print axioms RangeH.Marks.Clock.Turn.subst
#print axioms RangeH.Marks.Clock.Turns.subst
#print axioms RangeH.Marks.Clock.Turn.source
#print axioms RangeH.Marks.Clock.Catch.erase
#print axioms RangeH.Marks.Clock.Catch.subst
#print axioms RangeH.Marks.Clock.Layer.beta
#print axioms RangeH.Marks.Clock.Layer.root
#print axioms RangeH.Marks.Clock.Layer.weak
#print axioms RangeH.Marks.Clock.Layer.refl
#print axioms RangeH.Marks.Clock.Layer.red
#print axioms RangeH.Marks.Clock.Layer.weaken
#print axioms RangeH.Marks.Clock.Layer.rename
#print axioms RangeH.Marks.Clock.Layer.subst
#print axioms RangeH.Marks.Clock.Layer.plug
#print axioms RangeH.Marks.Clock.Layer.absInv
#print axioms RangeH.Marks.Clock.Layer.appInv
#print axioms RangeH.Marks.Clock.Turns.operator
#print axioms RangeH.Marks.Clock.Layer.project
#print axioms RangeH.Marks.Clock.OuterLayer.red
#print axioms RangeH.Marks.Clock.OuterLayer.refl
#print axioms RangeH.Marks.Clock.OuterLayer.subst
#print axioms RangeH.Marks.Clock.OuterLayer.absInv
#print axioms RangeH.Marks.Clock.OuterLayer.project
#print axioms RangeH.Marks.Clock.Turns.finish
#print axioms RangeH.Marks.Clock.Turns.close
#print axioms RangeH.Marks.Clock.OuterLayer.complete
#print axioms RangeH.Marks.Clock.Layers.red
#print axioms RangeH.Marks.Clock.Layers.absInv
#print axioms RangeH.Marks.Clock.Layers.project
#print axioms RangeH.Marks.Clock.Layers.budget
#print axioms RangeH.Marks.Clock.Loss.factor
#print axioms RangeH.Marks.Clock.Budget.trans
#print axioms RangeH.Marks.Clock.Limited.trans
#print axioms RangeH.Marks.Clock.Disagree.sol
#print axioms RangeH.Marks.Clock.Disagree.unbounded
#print axioms RangeH.Marks.Clock.limitedAgreement
#print axioms RangeH.Marks.Clock.layerAgreement
#print axioms RangeH.Marks.Clock.layerInterval
#print axioms RangeH.Marks.Clock.Layers.trans
#print axioms RangeH.Marks.Clock.Turn.layer
#print axioms RangeH.Marks.Clock.Turns.layers
#print axioms RangeH.Marks.Clock.turnInterval
#print axioms RangeH.Marks.Clock.Context.red
#print axioms RangeH.Marks.Clock.Contraction.red
#print axioms RangeH.Marks.Clock.Context.layer
#print axioms RangeH.Marks.Clock.Context.outer
#print axioms RangeH.Marks.Clock.Contraction.budget
#print axioms RangeH.Marks.Clock.Serial.red
#print axioms RangeH.Marks.Clock.Serial.append
#print axioms RangeH.Marks.Clock.serialExists
#print axioms RangeH.Marks.Clock.Serial.budget
#print axioms RangeH.Marks.Clock.persistentOfUnlimited
#print axioms RangeH.Marks.Clock.Serial.persistent
#print axioms RangeH.Marks.Clock.Disagree.persistent
#print axioms RangeH.Marks.Clock.intervalPersistent
#print axioms RangeH.Marks.Clock.Flat.refl
#print axioms RangeH.Marks.Clock.Flat.beta
#print axioms RangeH.Marks.Clock.Flat.single
#print axioms RangeH.Marks.Clock.Flat.red
#print axioms RangeH.Marks.Clock.flatAgreement
#print axioms RangeH.Marks.Clock.flatInterval
#print axioms RangeH.Marks.Clock.persistentWitness
#print axioms RangeH.Marks.Clock.Recurring.closed
#print axioms RangeH.Marks.Clock.Recurring.selected
#print axioms RangeH.Marks.Clock.Recurring.runs
#print axioms RangeH.Marks.Clock.Recurring.lowerSol
#print axioms RangeH.Marks.Clock.Recurring.comparison
#print axioms RangeH.Marks.Clock.Recurring.afterOne
#print axioms RangeH.Marks.Clock.Recurring.distinct
#print axioms RangeH.Marks.Clock.Recurring.both
#print axioms RangeH.Marks.Clock.Recurring.persistent
#print axioms RangeH.Marks.Clock.RedexTest.selectsStep
#print axioms RangeH.Marks.Clock.RedexTest.selectsSub
#print axioms RangeH.Marks.Clock.RedexTest.Order.refl
#print axioms RangeH.Marks.Clock.RedexTest.Even.preserved
#print axioms RangeH.Marks.Clock.RedexTest.Preserved.app
#print axioms RangeH.Marks.Clock.RedexTest.rawInk
#print axioms RangeH.Marks.Clock.RedexTest.Exact.red
#print axioms RangeH.Marks.Clock.RedexTest.Exact.refl
#print axioms RangeH.Marks.Clock.RedexTest.movesTrans
#print axioms RangeH.Marks.Clock.RedexTest.movesApp
#print axioms RangeH.Marks.Clock.RedexTest.movesAbs
#print axioms RangeH.Marks.Clock.RedexTest.Exact.trans
#print axioms RangeH.Marks.Clock.RedexTest.Exact.app
#print axioms RangeH.Marks.Clock.RedexTest.Exact.abs
#print axioms RangeH.Marks.Clock.RedexTest.agreeUp
#print axioms RangeH.Marks.Clock.RedexTest.agreeDown
#print axioms RangeH.Marks.Clock.RedexTest.agree
#print axioms RangeH.Marks.Clock.BinderTest.Even.redex
#print axioms RangeH.Marks.Clock.BinderTest.rawInk
#print axioms RangeH.Marks.Clock.BinderTest.asRedex
#print axioms RangeH.Marks.Clock.BinderTest.Exact.red
#print axioms RangeH.Marks.Clock.BinderTest.Exact.refl
#print axioms RangeH.Marks.Clock.BinderTest.Exact.trans
#print axioms RangeH.Marks.Clock.BinderTest.Exact.app
#print axioms RangeH.Marks.Clock.BinderTest.Exact.abs
#print axioms RangeH.Marks.Clock.BinderTest.Exact.transfer
#print axioms RangeH.Marks.Clock.BinderTest.agree
#print axioms RangeH.Marks.Clock.BinderTest.testRen
#print axioms RangeH.Marks.Clock.BinderTest.inkRen
#print axioms RangeH.Marks.Clock.BinderTest.cover
#print axioms RangeH.Marks.Clock.BinderTest.freeRoot
#print axioms RangeH.Marks.Clock.BinderTest.Clear.fill
#print axioms RangeH.Marks.Clock.BinderTest.Exact.beta
#print axioms RangeH.Marks.Clock.leadingPar
#print axioms RangeH.Marks.Clock.leadingSub
#print axioms RangeH.Marks.Clock.leadingLive
#print axioms RangeH.Marks.Clock.tallEven
#print axioms RangeH.Marks.Clock.leadingFixed
#print axioms RangeH.Marks.Clock.clearShort
#print axioms RangeH.Marks.Clock.Context.exact
#print axioms RangeH.Marks.Clock.Context.leading
#print axioms RangeH.Marks.Clock.Context.keepTall
#print axioms RangeH.Marks.Clock.Contraction.test
#print axioms RangeH.Marks.Clock.Contraction.short
#print axioms RangeH.Marks.Clock.shortAgreement
#print axioms RangeH.Marks.Clock.HeadTest.spineStep
#print axioms RangeH.Marks.Clock.HeadTest.faceStep
#print axioms RangeH.Marks.Clock.HeadTest.spineLive
#print axioms RangeH.Marks.Clock.HeadTest.faceLive
#print axioms RangeH.Marks.Clock.HeadTest.spineRen
#print axioms RangeH.Marks.Clock.HeadTest.faceRen
#print axioms RangeH.Marks.Clock.HeadTest.noFace
#print axioms RangeH.Marks.Clock.HeadTest.fresh
#print axioms RangeH.Marks.Clock.HeadTest.Retains.up
#print axioms RangeH.Marks.Clock.HeadTest.Retains.spine
#print axioms RangeH.Marks.Clock.HeadTest.Retains.faceSub
#print axioms RangeH.Marks.Clock.HeadTest.ownEven
#print axioms RangeH.Marks.Clock.HeadTest.clear
#print axioms RangeH.Marks.Clock.HeadTest.Same.abs
#print axioms RangeH.Marks.Clock.HeadTest.Same.app
#print axioms RangeH.Marks.Clock.HeadTest.Same.ctx
#print axioms RangeH.Marks.Clock.HeadTest.Same.clear
#print axioms RangeH.Marks.Clock.HeadTest.spineLength
#print axioms RangeH.Marks.Clock.HeadTest.length
#print axioms RangeH.Marks.Clock.HeadTest.result
#print axioms RangeH.Marks.Clock.HeadTest.hidden
#print axioms RangeH.Marks.Clock.HeadTest.same
#print axioms RangeH.Marks.Clock.HeadTest.exact
#print axioms RangeH.Marks.Clock.Disagree.single
#print axioms RangeH.Marks.Clock.HeadChain.First.unique
#print axioms RangeH.Marks.Clock.HeadChain.First.step
#print axioms RangeH.Marks.Clock.HeadChain.First.subst
#print axioms RangeH.Marks.Clock.HeadChain.First.left
#print axioms RangeH.Marks.Clock.HeadChain.First.right
#print axioms RangeH.Marks.Clock.HeadChain.First.live
#print axioms RangeH.Marks.Clock.HeadChain.First.peel
#print axioms RangeH.Marks.Clock.HeadChain.Runs.bound
#print axioms RangeH.Marks.Clock.HeadChain.Runs.step
#print axioms RangeH.Marks.Clock.HeadChain.Runs.subst
#print axioms RangeH.Marks.Clock.HeadChain.Runs.live
#print axioms RangeH.Marks.Clock.HeadChain.last
#print axioms RangeH.Marks.Clock.HeadChain.firstSpec
#print axioms RangeH.Marks.Clock.HeadChain.checkSpec
#print axioms RangeH.Marks.Clock.HeadChain.testEven
#print axioms RangeH.Marks.Clock.HeadChain.Block.ren
#print axioms RangeH.Marks.Clock.HeadChain.Block.sub
#print axioms RangeH.Marks.Clock.HeadChain.First.free
#print axioms RangeH.Marks.Clock.HeadChain.Like.refl
#print axioms RangeH.Marks.Clock.HeadChain.Like.flip
#print axioms RangeH.Marks.Clock.HeadChain.Like.ren
#print axioms RangeH.Marks.Clock.HeadChain.Like.fill
#print axioms RangeH.Marks.Clock.HeadChain.Like.plug
#print axioms RangeH.Marks.Clock.HeadChain.First.match
#print axioms RangeH.Marks.Clock.HeadChain.Runs.match
#print axioms RangeH.Marks.Clock.HeadChain.selected
#print axioms RangeH.Marks.Clock.HeadChain.Like.ctx
#print axioms RangeH.Marks.Clock.HeadChain.likeExact
#print axioms RangeH.Marks.Clock.Loss.zero
#print axioms RangeH.Marks.Clock.zeroLoss
#print axioms RangeH.Marks.Clock.Context.pair
#print axioms RangeH.Marks.Clock.Persistent.live
#print axioms RangeH.Marks.Clock.Disagree.one
#print axioms RangeH.Marks.Clock.RedexTest.cover
#print axioms RangeH.Marks.Clock.RedexTest.selectsRen
#print axioms RangeH.Marks.Clock.RedexTest.inkRen
#print axioms RangeH.Marks.Clock.RedexTest.plugFixed
#print axioms RangeH.Marks.Clock.RedexTest.exactFire
#print axioms RangeH.Marks.Clock.HeadChain.Arg.fill
#print axioms RangeH.Marks.Clock.HeadChain.Feed.first
#print axioms RangeH.Marks.Clock.HeadChain.Feed.blocks
#print axioms RangeH.Marks.Clock.HeadChain.Feed.fill
#print axioms RangeH.Marks.Clock.HeadChain.Feed.exact
#print axioms RangeH.Marks.Clock.feedAgreement
#print axioms RangeH.Marks.Clock.deltaAgreement
#print axioms RangeH.Marks.Clock.Contraction.noCreation
#print axioms RangeH.Marks.Clock.Serial.noCreation
#print axioms RangeH.Marks.Clock.Disagree.creates
#print axioms RangeH.Marks.Clock.intervalCreates
#print axioms RangeH.Marks.Clock.Persistent.openResult
#print axioms RangeH.Marks.Clock.selectorBound
#print axioms RangeH.Marks.Clock.Disagree.noSelector
#print axioms RangeH.Marks.Clock.Disagree.singleNecessary
#print axioms RangeH.Marks.Clock.intervalSingle
#print axioms RangeH.Marks.Clock.Disagree.across
#print axioms RangeH.Marks.Clock.Disagree.noStepSync
#print axioms RangeH.Marks.Clock.Once.abs
#print axioms RangeH.Marks.Clock.Once.left
#print axioms RangeH.Marks.Clock.Once.right
#print axioms RangeH.Marks.Clock.Context.par
#print axioms RangeH.Marks.Clock.Context.clearOrOnce
#print axioms RangeH.Marks.Clock.Disagree.clear
#print axioms RangeH.Marks.Clock.Disagree.swapLeft
#print axioms RangeH.Marks.Clock.Disagree.swapRight
#print axioms RangeH.Marks.Clock.Disagree.replaceStep
#print axioms RangeH.Marks.Clock.Disagree.argOpen
#print axioms RangeH.Marks.Clock.NormalTest.hnf
#print axioms RangeH.Marks.Clock.NormalTest.fixed
#print axioms RangeH.Marks.Clock.NormalTest.full
#print axioms RangeH.Marks.Clock.NormalTest.pruned
#print axioms RangeH.Marks.Clock.NormalTest.closePruning
#print axioms RangeH.Marks.Clock.NormalTest.clear
#print axioms RangeH.Marks.Clock.NormalTest.Near.below
#print axioms RangeH.Marks.Clock.NormalTest.Near.step
#print axioms RangeH.Marks.Clock.NormalTest.Near.subst
#print axioms RangeH.Marks.Clock.NormalTest.testSpec
#print axioms RangeH.Marks.Clock.NormalTest.selected
#print axioms RangeH.Marks.Clock.NormalTest.settled
#print axioms RangeH.Marks.Clock.NormalTest.preserved
#print axioms RangeH.Marks.Clock.NormalTest.resultLength
#print axioms RangeH.Marks.Clock.NormalTest.exact
#print axioms RangeH.Marks.Clock.normalAgreement
#print axioms RangeH.Marks.Clock.normalInterval
#print axioms RangeH.Marks.Clock.Rule.Dev.par
#print axioms RangeH.Marks.Clock.Rule.Dev.refl
#print axioms RangeH.Marks.Clock.Rule.Dev.mapRen
#print axioms RangeH.Marks.Clock.Rule.Dev.shift
#print axioms RangeH.Marks.Clock.Rule.Dev.mapSub
#print axioms RangeH.Marks.Clock.Rule.Dev.plug
#print axioms RangeH.Marks.Clock.Rule.Dev.cross
#print axioms RangeH.Marks.Clock.Rule.Dev.path
#print axioms RangeH.Marks.Clock.Rule.Path.red
#print axioms RangeH.Marks.Clock.Rule.Path.trans
#print axioms RangeH.Marks.Clock.Rule.Path.strip
#print axioms RangeH.Marks.Clock.Rule.Path.cross
#print axioms RangeH.Marks.Clock.Rule.unrestricted
#print axioms RangeH.Marks.Clock.Rule.Path.across
#print axioms RangeH.Marks.Clock.Rule.Path.under
#print axioms RangeH.Marks.Clock.Rule.Path.split
#print axioms RangeH.Marks.Clock.Rule.Path.app
#print axioms RangeH.Marks.Clock.Rule.anyDown
#print axioms RangeH.Marks.Clock.Rule.Dev.copy
#print axioms RangeH.Marks.Clock.Rule.Path.copy
#print axioms RangeH.Marks.Clock.Rule.Span.live
#print axioms RangeH.Marks.Clock.Rule.Fails.live
#print axioms RangeH.Marks.Clock.Rule.Fails.slide
#print axioms RangeH.Marks.Clock.Rule.close
#print axioms RangeH.Marks.Clock.Rule.Path.atLam
#print axioms RangeH.Marks.Clock.Rule.Path.plug
#print axioms RangeH.Marks.Clock.Rule.Path.separate
#print axioms RangeH.Marks.Clock.Rule.Free.step
#print axioms RangeH.Marks.Clock.Rule.Free.prune
#print axioms RangeH.Marks.Clock.Rule.depthZero
#print axioms RangeH.Marks.Clock.Rule.depthApp
#print axioms RangeH.Marks.Clock.Rule.depthFree
#print axioms RangeH.Marks.Clock.Rule.depthNeu
#print axioms RangeH.Marks.Clock.Rule.depthMono
#print axioms RangeH.Marks.Clock.Rule.Dev.bound
#print axioms RangeH.Marks.Clock.Rule.Path.bound
#print axioms RangeH.Marks.Clock.Rule.Path.remaining
#print axioms RangeH.Marks.Clock.Rule.Span.remaining
#print axioms RangeH.Marks.Clock.Rule.Path.unpaid
#print axioms RangeH.Marks.Clock.Rule.solve
#print axioms RangeH.Marks.Clock.Rule.agree
#print axioms RangeH.Marks.Clock.Rule.either
#print axioms RangeH.Marks.Clock.Rule.Free.rename
#print axioms RangeH.Marks.Clock.Rule.depthRename
#print axioms RangeH.Marks.Clock.Rule.Idle.prune
#print axioms RangeH.Marks.Clock.Rule.Idle.rename
#print axioms RangeH.Marks.Clock.Rule.Idle.wk
#print axioms RangeH.Marks.Clock.Rule.Idle.unused
#print axioms RangeH.Marks.Clock.Rule.Idle.upEnv
#print axioms RangeH.Marks.Clock.Rule.Idle.subst
#print axioms RangeH.Marks.Clock.Rule.Idle.body
#print axioms RangeH.Marks.Clock.Rule.Idle.plug
#print axioms RangeH.Marks.Clock.Rule.Idle.step
#print axioms RangeH.Marks.Clock.Rule.Idle.change
#print axioms RangeH.Marks.Clock.Rule.Local.neutral
#print axioms RangeH.Marks.Clock.Rule.Local.step
#print axioms RangeH.Marks.Clock.Rule.Local.prune
#print axioms RangeH.Marks.Clock.Rule.Local.subst
#print axioms RangeH.Marks.Clock.Rule.Frame.step
#print axioms RangeH.Marks.Clock.Rule.Frame.prune
#print axioms RangeH.Marks.Clock.Rule.Frame.subst
#print axioms RangeH.Marks.Clock.Rule.Frame.outside
#print axioms RangeH.Marks.Clock.Rule.Offers.step
#print axioms RangeH.Marks.Clock.Rule.Offers.prune
#print axioms RangeH.Marks.Clock.Rule.Offers.subst
#print axioms RangeH.Marks.Clock.Rule.Offers.wk
#print axioms RangeH.Marks.Clock.Rule.framesDown
#print axioms RangeH.Marks.Clock.Rule.Offers.again
#print axioms RangeH.Marks.Clock.Rule.Offers.call
#print axioms RangeH.Marks.Clock.Rule.Frame.bound
#print axioms RangeH.Marks.Clock.Rule.framesBounded
#print axioms RangeH.Marks.Clock.Rule.framesAgree
#print axioms RangeH.Marks.Clock.Context.dev
#print axioms RangeH.Marks.Clock.Context.path
#print axioms RangeH.Marks.Clock.Serial.within
#print axioms RangeH.Marks.Clock.Disagree.outside
#print axioms RangeH.Marks.Clock.framesInterval
#print axioms RangeH.Marks.Clock.Copies.duplicateStep
#print axioms RangeH.Marks.Clock.Copies.eraseStep
#print axioms RangeH.Marks.Clock.Copies.feedStep
#print axioms RangeH.Marks.Clock.Copies.body
#print axioms RangeH.Marks.Clock.Copies.unfoldStep
#print axioms RangeH.Marks.Clock.Copies.unfoldNext
#print axioms RangeH.Marks.Clock.Copies.unfoldMany
#print axioms RangeH.Marks.Clock.Copies.compare
#print axioms RangeH.Marks.Clock.Rule.escape
#print axioms RangeH.Marks.Clock.Rule.Cofinal.separate
#print axioms RangeH.Marks.Clock.Rule.Cofinal.red
#print axioms RangeH.Marks.Clock.Rule.cofinalOfPasses
#print axioms RangeH.Marks.Clock.Rule.normalCofinal
#print axioms RangeH.Marks.Clock.Rule.Path.abs
#print axioms RangeH.Marks.Clock.Rule.Path.wk
#print axioms RangeH.Marks.Clock.Rule.Path.box
#print axioms RangeH.Marks.Clock.Copies.mapUnrolled
#print axioms RangeH.Marks.Clock.Copies.develop
#print axioms RangeH.Marks.Clock.Copies.stage
#print axioms RangeH.Marks.Clock.Copies.cofinal
#print axioms RangeH.Marks.Clock.Flow.atVar
#print axioms RangeH.Marks.Clock.Events.fired
#print axioms RangeH.Marks.Clock.Events.after
#print axioms RangeH.Marks.Clock.Events.here
#print axioms RangeH.Marks.Clock.Events.later
#print axioms RangeH.Marks.Clock.Events.stopped
#print axioms RangeH.Marks.Clock.Events.get
#print axioms RangeH.Marks.Clock.Events.located
#print axioms RangeH.Marks.Clock.Events.compare
#print axioms RangeH.Marks.Clock.Events.projection
#print axioms RangeH.Marks.Clock.Events.Along.trans
#print axioms RangeH.Marks.Clock.Events.Along.through
#print axioms RangeH.Marks.Clock.Events.Chain.reverse
#print axioms RangeH.Marks.Clock.Events.trace
#print axioms RangeH.Marks.Clock.Events.traceEither
#print axioms RangeH.Marks.Clock.Events.ends
#print axioms RangeH.Marks.Clock.Events.finish
#print axioms RangeH.Marks.Clock.Events.first
#print axioms RangeH.Marks.Clock.Events.drift
#print axioms RangeH.Marks.Clock.Parts.apps
#print axioms RangeH.Marks.Clock.Parts.trans
#print axioms RangeH.Marks.Clock.Parts.structural
#print axioms RangeH.Marks.Clock.Events.reached
#print axioms RangeH.Marks.Clock.Events.available
#print axioms RangeH.Marks.Clock.Events.traceRange
#print axioms RangeH.Marks.Clock.Events.readOff
#print axioms RangeH.Marks.Clock.Events.together
#print axioms RangeH.Marks.Clock.Sequence.same
#print axioms RangeH.Marks.Clock.Sequence.between
#print axioms RangeH.Marks.Clock.Sequence.both
#print axioms RangeH.Marks.Clock.Sequence.distinct
#print axioms RangeH.Marks.Clock.Pop.substitute
#print axioms RangeH.Marks.Clock.Events.substitute
#print axioms RangeH.Marks.Clock.Events.endsAtVariable
#print axioms RangeH.Marks.Clock.Events.bypass
#print axioms RangeH.Marks.Clock.Events.hop
#print axioms RangeH.Marks.Clock.Events.hops
#print axioms RangeH.Marks.Clock.Events.accessible
#print axioms RangeH.Marks.Clock.Events.add
#print axioms RangeH.Marks.Clock.Events.tail
#print axioms RangeH.Marks.Clock.Events.extend
#print axioms RangeH.Marks.Clock.comparableIdentity
#print axioms RangeH.Marks.Clock.identityIff
#print axioms RangeH.Marks.Clock.Parts.identity
#print axioms RangeH.Marks.Clock.Events.jump
#print axioms RangeH.Marks.Clock.Events.select
#print axioms RangeH.Marks.Clock.OrderedRun.withoutIdentity
#print axioms RangeH.Marks.Clock.Sequence.proper
#print axioms RangeH.Marks.Clock.Turns.reflect
#print axioms RangeH.Marks.Clock.Turns.inside
#print axioms RangeH.Marks.Clock.Turns.between
#print axioms RangeH.Marks.Clock.Events.identical
#print axioms RangeH.Marks.Clock.Aim.undo
#print axioms RangeH.Marks.Clock.Aim.abs
#print axioms RangeH.Marks.Clock.Aim.app
#print axioms RangeH.Marks.Clock.Aim.live
#print axioms RangeH.Marks.Clock.Events.children
#print axioms RangeH.Marks.Clock.Events.extract
#print axioms RangeH.Marks.Clock.Witness.unbounded
#print axioms RangeH.Marks.Clock.orderedCriterion
#print axioms RangeH.Marks.Clock.strictSequences
#print axioms RangeH.Marks.Clock.strictSequencesOfBelow
#print axioms RangeH.Marks.Clock.ChainBound.targets
#print axioms RangeH.Marks.Clock.ChainBound.agree
#print axioms RangeH.Marks.Clock.ChainBound.separate
#print axioms RangeH.Marks.Clock.Tied.congr
#print axioms RangeH.Marks.Clock.Tied.live
#print axioms RangeH.Marks.Clock.Tied.noBound
#print axioms RangeH.Marks.Clock.Witness.tied
#print axioms RangeH.Marks.Clock.Tied.next
#print axioms RangeH.Marks.Clock.orderedRuns
#print axioms RangeH.Marks.Clock.OrderedRun.length
#print axioms RangeH.Marks.Clock.Tied.nested
#print axioms RangeH.Marks.Clock.Towers.closed
#print axioms RangeH.Marks.Clock.Towers.fires
#print axioms RangeH.Marks.Clock.Towers.opens
#print axioms RangeH.Marks.Clock.Towers.fixed
#print axioms RangeH.Marks.Clock.Towers.inside
#print axioms RangeH.Marks.Clock.Towers.run
#print axioms RangeH.Marks.Clock.Towers.same
#print axioms RangeH.Marks.Clock.Towers.Good.seedTerm
#print axioms RangeH.Marks.Clock.Towers.Good.children
#print axioms RangeH.Marks.Clock.Towers.Good.rename
#print axioms RangeH.Marks.Clock.Towers.Good.next
#print axioms RangeH.Marks.Clock.Towers.Good.inside
#print axioms RangeH.Marks.Clock.Towers.Good.last
#print axioms RangeH.Marks.Clock.Towers.bounded
#print axioms RangeH.Marks.Clock.Towers.many
#print axioms RangeH.Marks.Clock.Towers.prefixTower
#print axioms RangeH.Marks.Clock.Towers.ordered
#print axioms RangeH.Marks.Clock.Towers.proper
#print axioms RangeH.Marks.Clock.Towers.unbounded
#print axioms RangeH.Marks.Clock.Pair.live
#print axioms RangeH.Marks.Clock.Pair.finish
#print axioms RangeH.Marks.Clock.Pair.nested
#print axioms RangeH.Marks.Clock.Blocked.red
#print axioms RangeH.Marks.Clock.Blocked.split
#print axioms RangeH.Marks.Clock.Blocked.compare
#print axioms RangeH.Marks.Clock.Calls.bound
#print axioms RangeH.Marks.Clock.Calls.last
#print axioms RangeH.Marks.Clock.Calls.parts
#print axioms RangeH.Marks.Clock.Calls.compare
#print axioms RangeH.Marks.Clock.Calls.ordered
#print axioms RangeH.Marks.Clock.Rule.Path.casesApp
#print axioms RangeH.Marks.Clock.Rule.Crosses.cut
#print axioms RangeH.Marks.Clock.Rule.Crosses.moves
#print axioms RangeH.Marks.Clock.Rule.Crosses.path
#print axioms RangeH.Marks.Clock.Rule.Divides.order
#print axioms RangeH.Marks.Clock.Rule.Divides.back
#print axioms RangeH.Marks.Clock.Rule.firstCrossing
#print axioms RangeH.Marks.Clock.Rule.noCrossing
#print axioms RangeH.Marks.Clock.Rule.CallsShorter
#print axioms RangeH.Marks.Clock.Rule.Crosses.drop
#print axioms RangeH.Marks.Clock.Rule.Crosses.incomparable
#print axioms RangeH.Marks.Clock.Rule.falling
#print axioms RangeH.Marks.Clock.Rule.Exposed.subst
#print axioms RangeH.Marks.Clock.Rule.Visible.step
#print axioms RangeH.Marks.Clock.Rule.Exposed.step
#print axioms RangeH.Marks.Clock.Rule.exposedDecreasing
#print axioms RangeH.Marks.Clock.Rule.Exposed.dead
#print axioms RangeH.Marks.Clock.Rule.Exposed.returns
#print axioms RangeH.Marks.Clock.Rule.Exposed.abs
#print axioms RangeH.Marks.Clock.Rule.Exposed.identity
#print axioms RangeH.Marks.Clock.Rule.Exposed.openApp
#print axioms RangeH.Marks.Clock.Rule.BlockedOfNeutral
#print axioms RangeH.Marks.Clock.Rule.Exposed.feed
#print axioms RangeH.Marks.Clock.Rule.exposedAgree
#print axioms RangeH.Marks.Clock.Rule.exposedInterval
#print axioms RangeH.Marks.Clock.InstanceOf.original
#print axioms RangeH.Marks.Clock.InstanceOf.subst
#print axioms RangeH.Marks.Clock.InstanceOf.live
#print axioms RangeH.Marks.Clock.Serial.generatedPath
#print axioms RangeH.Marks.Clock.InstanceOf.exceptional
#print axioms RangeH.Marks.Clock.generatedDecreasing
#print axioms RangeH.Marks.Clock.Disagree.exception
#print axioms RangeH.Marks.Wrap.etaRen
#print axioms RangeH.Marks.Wrap.etaSub
#print axioms RangeH.Marks.Wrap.etaApp
#print axioms RangeH.Marks.Wrap.freshArg
#print axioms RangeH.Marks.Wrap.etaSol
#print axioms RangeH.Marks.Wrap.Expansion.rename
#print axioms RangeH.Marks.Wrap.Expansion.subst
#print axioms RangeH.Marks.Wrap.Expansion.plug
#print axioms RangeH.Marks.Wrap.Expansion.live
#print axioms RangeH.Marks.Wrap.boxed
#print axioms RangeH.Marks.Wrap.representing
#print axioms RangeH.Marks.Wrap.Rep.expansion
#print axioms RangeH.Marks.Wrap.Rep.rename
#print axioms RangeH.Marks.Wrap.Rep.subst
#print axioms RangeH.Marks.Wrap.Rep.plug
#print axioms RangeH.Marks.Wrap.encodeRen
#print axioms RangeH.Marks.Wrap.shape
#print axioms RangeH.Marks.Wrap.Rep.dead
#print axioms RangeH.Marks.Wrap.Rep.reflect
#print axioms RangeH.Marks.Wrap.shapeIff
#print axioms RangeH.Marks.Wrap.Boxed.par
#print axioms RangeH.Marks.Wrap.Rep.par
#print axioms RangeH.Marks.Wrap.Rep.red
#print axioms RangeH.Marks.Wrap.openFn
#print axioms RangeH.Marks.Wrap.Grow.red
#print axioms RangeH.Marks.Wrap.Grow.rename
#print axioms RangeH.Marks.Wrap.Grow.map
#print axioms RangeH.Marks.Wrap.Trim.rename
#print axioms RangeH.Marks.Wrap.Trim.map
#print axioms RangeH.Marks.Wrap.Trim.par
#print axioms RangeH.Marks.Wrap.Path.red
#print axioms RangeH.Marks.Wrap.start
#print axioms RangeH.Marks.Wrap.Decor.top
#print axioms RangeH.Marks.Wrap.Decor.rep
#print axioms RangeH.Marks.Wrap.Decor.rename
#print axioms RangeH.Marks.Wrap.Decor.subst
#print axioms RangeH.Marks.Wrap.Decor.plug
#print axioms RangeH.Marks.Wrap.Decor.trim
#print axioms RangeH.Marks.Wrap.Decor.expose
#print axioms RangeH.Marks.Wrap.Decor.apply
#print axioms RangeH.Marks.Wrap.Decor.parallel
#print axioms RangeH.Marks.Wrap.Decor.simulate
#print axioms RangeH.Marks.Wrap.simulate
#print axioms RangeH.Marks.Wrap.equality
#print axioms RangeH.Marks.Wrap.order
#print axioms RangeH.Marks.Wrap.etaBdd
#print axioms RangeH.Marks.Wrap.encodeBdd
#print axioms RangeH.Marks.Wrap.criterion
#print axioms RangeH.Marks.Wrap.forkCriterion
#print axioms RangeH.Marks.Wrap.joinCriterion
#print axioms RangeH.Marks.Wrap.passLam
#print axioms RangeH.Marks.Wrap.passOther
#print axioms RangeH.Marks.Wrap.passApply
#print axioms RangeH.Marks.Wrap.Boxed.pass
#print axioms RangeH.Marks.Wrap.Rep.pass
#print axioms RangeH.Marks.Wrap.Rep.passes
#print axioms RangeH.Marks.Wrap.Rep.sync
#print axioms RangeH.Marks.Wrap.Trim.pass
#print axioms RangeH.Marks.Wrap.Trim.sync
#print axioms RangeH.Marks.Wrap.Grow.within
#print axioms RangeH.Marks.Wrap.Grow.agree
#print axioms RangeH.Marks.Wrap.Grow.meet
#print axioms RangeH.Marks.Wrap.Path.develop
#print axioms RangeH.Marks.Wrap.nextFork
#print axioms RangeH.Marks.Wrap.nextJoin
#print axioms RangeH.Marks.Wrap.invisible
#print axioms RangeH.Marks.Wrap.unaligned
#print axioms RangeH.Marks.Clock.Rule.variableFixed
#print axioms RangeH.Marks.Wrap.tagInv
#print axioms RangeH.Marks.Wrap.unbox
#print axioms RangeH.Marks.Wrap.canonical
#print axioms RangeH.Marks.Wrap.canonicalBox
#print axioms RangeH.Marks.Wrap.Boxed.passes
#print axioms RangeH.Marks.Wrap.stage
#print axioms RangeH.Marks.Wrap.recover
#print axioms RangeH.Marks.Wrap.advance
#print axioms RangeH.Marks.Wrap.synchronize
#print axioms RangeH.Marks.Wrap.lag
#print axioms RangeH.Marks.Wrap.Rep.align
#print axioms RangeH.Marks.Wrap.aligned
#print axioms RangeH.Marks.Wrap.renameInv
#print axioms RangeH.Marks.Clock.Rule.Dev.copyUp
#print axioms RangeH.Marks.Clock.Rule.Path.copyUp
#print axioms RangeH.Marks.Clock.Rule.Path.idFixed
#print axioms RangeH.Marks.Clock.Rule.Path.idAcross
#print axioms RangeH.Marks.Clock.Rule.Path.idUp
#print axioms RangeH.Marks.Clock.Rule.Path.idDown
#print axioms RangeH.Marks.Clock.Rule.Decreasing.bypass
#print axioms RangeH.Marks.Clock.Rule.directUp
#print axioms RangeH.Marks.Clock.Rule.directDown
#print axioms RangeH.Marks.Clock.Rule.directBypass
#print axioms RangeH.Marks.Clock.Rule.Path.skip
#print axioms RangeH.Marks.Clock.Rule.bypassLeft
#print axioms RangeH.Marks.Clock.Rule.bypassRight
#print axioms RangeH.Marks.Clock.Rule.Span.bypass
#print axioms RangeH.Marks.Clock.Rule.bypassBelow
#print axioms RangeH.Marks.Clock.Rule.bypassAbove
#print axioms RangeH.Marks.Clock.Rule.bypassAgree
#print axioms RangeH.Marks.Clock.Rule.directAgree
#print axioms RangeH.Marks.Clock.Rule.Options.agree
#print axioms RangeH.Marks.Clock.Rule.Options.interval
#print axioms RangeH.Marks.Clock.Turn.divide
#print axioms RangeH.Marks.Clock.Rule.Path.project
#print axioms RangeH.Marks.Clock.Complete.prepend
#print axioms RangeH.Marks.Clock.Rule.Path.liftTurn
#print axioms RangeH.Marks.Clock.finishRuns
#print axioms RangeH.Marks.Clock.Rule.returning
#print axioms RangeH.Marks.Clock.Rule.toApp
#print axioms RangeH.Marks.Clock.Rule.pullTurn
#print axioms RangeH.Marks.Clock.Rule.toLam
#print axioms RangeH.Marks.Clock.FinalRuns.red
#print axioms RangeH.Marks.Clock.FinalRuns.agree
#print axioms RangeH.Marks.Thunk.renDelay
#print axioms RangeH.Marks.Thunk.subDelay
#print axioms RangeH.Marks.Thunk.subWrap
#print axioms RangeH.Marks.Thunk.renWrap
#print axioms RangeH.Marks.Thunk.release
#print axioms RangeH.Marks.Thunk.represent
#print axioms RangeH.Marks.Thunk.Rep.rename
#print axioms RangeH.Marks.Thunk.Rep.remark
#print axioms RangeH.Marks.Thunk.Rep.subst
#print axioms RangeH.Marks.Thunk.Rep.plug
#print axioms RangeH.Marks.Thunk.delayPar
#print axioms RangeH.Marks.Thunk.absInv
#print axioms RangeH.Marks.Thunk.Rep.par
#print axioms RangeH.Marks.Thunk.Rep.red
#print axioms RangeH.Marks.Thunk.delayLive
#print axioms RangeH.Marks.Thunk.wrapEval
#print axioms RangeH.Marks.Thunk.fromOriginal
#print axioms RangeH.Marks.Thunk.toOriginal
#print axioms RangeH.Marks.Thunk.Rep.live
#print axioms RangeH.Marks.Thunk.delayShape
#print axioms RangeH.Marks.Thunk.shape
#print axioms RangeH.Marks.Thunk.undelay
#print axioms RangeH.Marks.Thunk.Rep.reflect
#print axioms RangeH.Marks.Thunk.shapeIff
#print axioms RangeH.Marks.Thunk.Make.returns
#print axioms RangeH.Marks.Thunk.Make.rename
#print axioms RangeH.Marks.Thunk.Make.map
#print axioms RangeH.Marks.Thunk.Make.hold
#print axioms RangeH.Marks.Thunk.start
#print axioms RangeH.Marks.Thunk.Decor.rename
#print axioms RangeH.Marks.Thunk.Decor.subst
#print axioms RangeH.Marks.Thunk.Decor.plug
#print axioms RangeH.Marks.Thunk.Decor.expose
#print axioms RangeH.Marks.Thunk.Decor.parallel
#print axioms RangeH.Marks.Thunk.Decor.simulate
#print axioms RangeH.Marks.Thunk.Trim.refl
#print axioms RangeH.Marks.Thunk.Trim.rename
#print axioms RangeH.Marks.Thunk.Trim.map
#print axioms RangeH.Marks.Thunk.Trim.par
#print axioms RangeH.Marks.Thunk.Trim.frames
#print axioms RangeH.Marks.Thunk.passWrap
#print axioms RangeH.Marks.Thunk.Trim.pass
#print axioms RangeH.Marks.Thunk.Trim.sync
#print axioms RangeH.Marks.Thunk.Path.red
#print axioms RangeH.Marks.Thunk.Decor.finish
#print axioms RangeH.Marks.Thunk.simulate
#print axioms RangeH.Marks.Thunk.equality
#print axioms RangeH.Marks.Thunk.order
#print axioms RangeH.Marks.Thunk.delayBdd
#print axioms RangeH.Marks.Thunk.encodeBdd
#print axioms RangeH.Marks.Thunk.criterion
#print axioms RangeH.Marks.Thunk.forkCriterion
#print axioms RangeH.Marks.Thunk.joinCriterion
#print axioms RangeH.Marks.Thunk.Plain.rename
#print axioms RangeH.Marks.Thunk.Plain.delayTerm
#print axioms RangeH.Marks.Thunk.plain
#print axioms RangeH.Marks.Thunk.Plain.sides
#print axioms RangeH.Marks.Thunk.Plain.body
#print axioms RangeH.Marks.Thunk.delayNe
#print axioms RangeH.Marks.Thunk.Plain.marked
#print axioms RangeH.Marks.Thunk.Plain.noDelay
#print axioms RangeH.Marks.Thunk.Trim.atVar
#print axioms RangeH.Marks.Thunk.Trim.atId
#print axioms RangeH.Marks.Thunk.belowId
#print axioms RangeH.Marks.Thunk.wrapTurn
#print axioms RangeH.Marks.Thunk.towerRun
#print axioms RangeH.Marks.Thunk.Trim.atMarker
#print axioms RangeH.Marks.Thunk.Ahead.paths
#print axioms RangeH.Marks.Thunk.Ahead.eqH
#print axioms RangeH.Marks.Thunk.Offset.eqH
#print axioms RangeH.Marks.Thunk.Ahead.sync
#print axioms RangeH.Marks.Thunk.Offset.sync
#print axioms RangeH.Marks.Thunk.Ahead.right
#print axioms RangeH.Marks.Thunk.Ahead.call
#print axioms RangeH.Marks.Thunk.Offset.calls
#print axioms RangeH.Marks.Thunk.Site.eqH
#print axioms RangeH.Marks.Thunk.testOf
#print axioms RangeH.Marks.Thunk.Test.site
#print axioms RangeH.Marks.Thunk.Test.collapse
#print axioms RangeH.Marks.Thunk.operatorCriterion
#print axioms RangeH.Marks.Thunk.Sample.run
#print axioms RangeH.Marks.Thunk.Sample.ahead
#print axioms RangeH.Marks.Thunk.Sample.live
#print axioms RangeH.Marks.Thunk.Sample.reflect
#print axioms RangeH.Marks.Thunk.Sample.shapeIff
#print axioms RangeH.Marks.Thunk.Sample.apart
#print axioms RangeH.Marks.Thunk.Sample.site
#print axioms RangeH.Marks.Thunk.Sample.proper
#print axioms RangeH.Marks.Clock.Events.childrenOf
#print axioms RangeH.Marks.Clock.intervalFailure
#print axioms RangeH.Marks.Clock.Events.Skip.direct
#print axioms RangeH.Marks.Clock.Events.skipAccessible
#print axioms RangeH.Marks.Clock.Events.Skip.discard
#print axioms RangeH.Marks.Clock.Events.skipHops
#print axioms RangeH.Marks.Clock.Events.Hot.inner
#print axioms RangeH.Marks.Clock.Events.bypassUnused
#print axioms RangeH.Marks.Clock.Events.AccessibleAt.extend
#print axioms RangeH.Marks.Clock.Events.chooseUse
#print axioms RangeH.Marks.Clock.spreadStable
#print axioms RangeH.Marks.Clock.Spread.heights
#print axioms RangeH.Marks.Clock.Link.skew
#print axioms RangeH.Marks.Clock.spreadPlain
#print axioms RangeH.Marks.Clock.Events.Hot.project
#print axioms RangeH.Marks.Clock.Events.Hot.across
#print axioms RangeH.Marks.Clock.Events.Hot.same
#print axioms RangeH.Marks.Clock.Events.Hot.shift
#print axioms RangeH.Marks.Clock.Events.centredShift
#print axioms RangeH.Marks.Clock.Events.innerChain
#print axioms RangeH.Marks.Clock.Events.activeAt
#print axioms RangeH.Marks.Clock.Events.extractActive
#print axioms RangeH.Marks.Clock.ActiveWitness.tied
#print axioms RangeH.Marks.Clock.activeFailure
#print axioms RangeH.Marks.Clock.ActiveBound.agree
#print axioms RangeH.Marks.Clock.Tied.active
#print axioms RangeH.Marks.Clock.ActiveBound.separate
#print axioms RangeH.Marks.Clock.Pair.active
#print axioms RangeH.Marks.Clock.Tied.nestedActive
#print axioms RangeH.Marks.Clock.Towers.Idle.seedTerm
#print axioms RangeH.Marks.Clock.Towers.Idle.rename
#print axioms RangeH.Marks.Clock.Towers.Idle.sides
#print axioms RangeH.Marks.Clock.Towers.Idle.turn
#print axioms RangeH.Marks.Clock.Towers.Idle.inside
#print axioms RangeH.Marks.Clock.Towers.Idle.last
#print axioms RangeH.Marks.Clock.Towers.activeBound
#print axioms RangeH.Marks.Clock.Towers.stronger
#print axioms RangeH.Marks.Clock.Iteration.opRed
#print axioms RangeH.Marks.Clock.Iteration.unpad
#print axioms RangeH.Marks.Clock.Iteration.seedRed
#print axioms RangeH.Marks.Clock.Iteration.iterClosed
#print axioms RangeH.Marks.Clock.Iteration.seedClosed
#print axioms RangeH.Marks.Clock.Iteration.callClosed
#print axioms RangeH.Marks.Clock.Iteration.rowClosed
#print axioms RangeH.Marks.Clock.Iteration.subPad
#print axioms RangeH.Marks.Clock.Iteration.increment
#print axioms RangeH.Marks.Clock.Iteration.expose
#print axioms RangeH.Marks.Clock.Iteration.thenTurns
#print axioms RangeH.Marks.Clock.Iteration.layer
#print axioms RangeH.Marks.Clock.Iteration.peel
#print axioms RangeH.Marks.Clock.Iteration.done
#print axioms RangeH.Marks.Clock.Iteration.result
#print axioms RangeH.Marks.Clock.Iteration.openPair
#print axioms RangeH.Marks.Clock.Iteration.opens
#print axioms RangeH.Marks.Clock.Iteration.finish
#print axioms RangeH.Marks.Clock.Iteration.live
#print axioms RangeH.Marks.Clock.Iteration.rowLive
#print axioms RangeH.Marks.Clock.Iteration.visit
#print axioms RangeH.Marks.Clock.Iteration.enters
#print axioms RangeH.Marks.Clock.Iteration.used
#print axioms RangeH.Marks.Clock.Iteration.insideOp
#print axioms RangeH.Marks.Clock.Iteration.notId
#print axioms RangeH.Marks.Clock.Iteration.sameOp
#print axioms RangeH.Marks.Clock.Iteration.atEntry
#print axioms RangeH.Marks.Clock.Iteration.entries
#print axioms RangeH.Marks.Clock.Iteration.rowActive
#print axioms RangeH.Marks.Clock.Iteration.noBound
#print axioms RangeH.Marks.Clock.Iteration.nested
#print axioms RangeH.Marks.Clock.Iteration.iterId
#print axioms RangeH.Marks.Clock.Iteration.Simple.seedTerm
#print axioms RangeH.Marks.Clock.Iteration.Simple.iterTerm
#print axioms RangeH.Marks.Clock.Iteration.Simple.sides
#print axioms RangeH.Marks.Clock.Iteration.Simple.turn
#print axioms RangeH.Marks.Clock.Iteration.Simple.inside
#print axioms RangeH.Marks.Clock.Iteration.Simple.last
#print axioms RangeH.Marks.Clock.Iteration.small
#print axioms RangeH.Marks.Clock.Iteration.remove
#print axioms RangeH.Marks.Clock.Iteration.noTie
#print axioms RangeH.Marks.Clock.Iteration.examples
#print axioms RangeH.Marks.Clock.Iteration.iterRed
#print axioms RangeH.Marks.Clock.Iteration.callRed
#print axioms RangeH.Marks.Clock.Iteration.rowClass
#print axioms RangeH.Marks.Clock.pairedSlot
#print axioms RangeH.Marks.Clock.jointSlot
#print axioms RangeH.Marks.Clock.demandLeft
#print axioms RangeH.Marks.Clock.demandRight
#print axioms RangeH.Marks.Clock.blank
#print axioms RangeH.Marks.Clock.demandSlot
#print axioms RangeH.Marks.Clock.Required.mono
#print axioms RangeH.Marks.Clock.Focus.whole
#print axioms RangeH.Marks.Clock.Focus.lift
#print axioms RangeH.Marks.Clock.Focus.live
#print axioms RangeH.Marks.Clock.Focus.along
#print axioms RangeH.Marks.Clock.Focus.undo
#print axioms RangeH.Marks.Clock.Focus.abs
#print axioms RangeH.Marks.Clock.Focus.app
#print axioms RangeH.Marks.Clock.Events.Nest.during
#print axioms RangeH.Marks.Clock.Events.Nest.live
#print axioms RangeH.Marks.Clock.Events.Nest.across
#print axioms RangeH.Marks.Clock.Events.Nest.same
#print axioms RangeH.Marks.Clock.Events.Nest.project
#print axioms RangeH.Marks.Clock.Events.Nest.pull
#print axioms RangeH.Marks.Clock.Events.linkTrans
#print axioms RangeH.Marks.Clock.Events.Shadow.refl
#print axioms RangeH.Marks.Clock.Events.Shadow.along
#print axioms RangeH.Marks.Clock.Events.Charge.above
#print axioms RangeH.Marks.Clock.Events.Descent.extend
#print axioms RangeH.Marks.Clock.Events.Descent.prepend
#print axioms RangeH.Marks.Clock.Events.forward
#print axioms RangeH.Marks.Clock.Events.quietRun
#print axioms RangeH.Marks.Clock.Events.exposeLambda
#print axioms RangeH.Marks.Clock.Events.discard
#print axioms RangeH.Marks.Clock.Events.skipHigh
#print axioms RangeH.Marks.Clock.Events.advance
#print axioms RangeH.Marks.Clock.Events.lastAt
#print axioms RangeH.Marks.Clock.Events.beforeCut
#print axioms RangeH.Marks.Clock.Events.chooseDemand
#print axioms RangeH.Marks.Clock.Events.shadowChildren
#print axioms RangeH.Marks.Clock.Events.Nest.cross
#print axioms RangeH.Marks.Clock.Events.demandRows
#print axioms RangeH.Marks.Clock.Events.cannotBypass
#print axioms RangeH.Marks.Clock.Hole.reverseLift
#print axioms RangeH.Marks.Clock.Hole.renamePruning
#print axioms RangeH.Marks.Clock.Hole.EnvAt.under
#print axioms RangeH.Marks.Clock.Hole.EnvAt.fixed
#print axioms RangeH.Marks.Clock.Hole.Located.down
#print axioms RangeH.Marks.Clock.Hole.missing
#print axioms RangeH.Marks.Clock.Hole.Mask.test
#print axioms RangeH.Marks.Clock.Hole.Test.jump
#print axioms RangeH.Marks.Clock.Hole.Returns.bypass
#print axioms RangeH.Marks.Clock.ignore
#print axioms RangeH.Marks.Clock.Events.Charge.active
#print axioms RangeH.Marks.Clock.Events.demandAt
#print axioms RangeH.Marks.Clock.Events.extractDemand
#print axioms RangeH.Marks.Clock.DemandWitness.tied
#print axioms RangeH.Marks.Clock.demandFailure
#print axioms RangeH.Marks.Clock.DemandBound.agree
#print axioms RangeH.Marks.Clock.Tied.demand
#print axioms RangeH.Marks.Clock.DemandBound.separate
#print axioms RangeH.Marks.Clock.Pair.demand
#print axioms RangeH.Marks.Clock.Tied.nestedDemand
#print axioms RangeH.Marks.Clock.Iteration.Padded.rename
#print axioms RangeH.Marks.Clock.Iteration.Padded.seedTerm
#print axioms RangeH.Marks.Clock.Iteration.Padded.iterTerm
#print axioms RangeH.Marks.Clock.Iteration.Padded.sides
#print axioms RangeH.Marks.Clock.Iteration.Padded.turn
#print axioms RangeH.Marks.Clock.Iteration.Padded.inside
#print axioms RangeH.Marks.Clock.Iteration.Padded.last
#print axioms RangeH.Marks.Clock.Iteration.sparse
#print axioms RangeH.Marks.Clock.Iteration.demandBound
#print axioms RangeH.Marks.Clock.Iteration.strictImprovement
#print axioms RangeH.Marks.Clock.Hole.receive
#print axioms RangeH.Marks.Clock.Hole.requiredReturn
#print axioms RangeH.Marks.Clock.EtaRows.iterClosed
#print axioms RangeH.Marks.Clock.EtaRows.seedClosed
#print axioms RangeH.Marks.Clock.EtaRows.callClosed
#print axioms RangeH.Marks.Clock.EtaRows.rowClosed
#print axioms RangeH.Marks.Clock.EtaRows.iterRed
#print axioms RangeH.Marks.Clock.EtaRows.increment
#print axioms RangeH.Marks.Clock.EtaRows.peel
#print axioms RangeH.Marks.Clock.EtaRows.opens
#print axioms RangeH.Marks.Clock.EtaRows.finish
#print axioms RangeH.Marks.Clock.EtaRows.live
#print axioms RangeH.Marks.Clock.EtaRows.rowLive
#print axioms RangeH.Marks.Clock.EtaRows.visit
#print axioms RangeH.Marks.Clock.EtaRows.enters
#print axioms RangeH.Marks.Clock.EtaRows.notId
#print axioms RangeH.Marks.Clock.EtaRows.recover
#print axioms RangeH.Marks.Clock.EtaRows.required
#print axioms RangeH.Marks.Clock.EtaRows.entries
#print axioms RangeH.Marks.Clock.EtaRows.used
#print axioms RangeH.Marks.Clock.EtaRows.rowActive
#print axioms RangeH.Marks.Clock.EtaRows.rowDemand
#print axioms RangeH.Marks.Clock.EtaRows.maskOperator
#print axioms RangeH.Marks.Clock.EtaRows.noReturn
#print axioms RangeH.Marks.Clock.EtaRows.rowTest
#print axioms RangeH.Marks.Clock.EtaRows.noBound
#print axioms RangeH.Marks.Clock.EtaRows.repeated
#print axioms RangeH.Marks.Clock.EtaRows.layerStep
#print axioms RangeH.Marks.Clock.EtaRows.layerPasses
#print axioms RangeH.Marks.Clock.EtaRows.unfoldLayers
#print axioms RangeH.Marks.Clock.EtaRows.layerSize
#print axioms RangeH.Marks.Clock.EtaRows.layersSize
#print axioms RangeH.Marks.Clock.EtaRows.noTie
#print axioms RangeH.Marks.Clock.EtaRows.nested
#print axioms RangeH.Marks.Clock.EtaRows.rigidEntry
#print axioms RangeH.Marks.Clock.Forwards.above
#print axioms RangeH.Marks.Clock.Events.forwardsAt
#print axioms RangeH.Marks.Clock.Events.forwardsLater
#print axioms RangeH.Marks.Clock.toBelow
#print axioms RangeH.Marks.Clock.StableEdge.fixOp
#print axioms RangeH.Marks.Clock.Focus.rightOnly
#print axioms RangeH.Marks.Clock.Parts.operators
#print axioms RangeH.Marks.Clock.Split.operators
#print axioms RangeH.Marks.Clock.Flow.raise
#print axioms RangeH.Marks.Clock.Events.rightHere
#print axioms RangeH.Marks.Clock.Events.rightLater
#print axioms RangeH.Marks.Clock.Events.raiseBoth
#print axioms RangeH.Marks.Clock.Events.shiftRight
#print axioms RangeH.Marks.Clock.Events.forwardEdge
#print axioms RangeH.Marks.Clock.Tied.forward
#print axioms RangeH.Marks.Clock.Pair.forward
#print axioms RangeH.Marks.Clock.ForwardBound.separate
#print axioms RangeH.Marks.Clock.DemandBound.forward
#print axioms RangeH.Marks.Clock.redNormalAbove
#print axioms RangeH.Marks.Clock.oneClassOfNormal
#print axioms RangeH.Marks.Clock.syncOfNormal
#print axioms RangeH.Marks.Clock.EtaRows.Tower.rename
#print axioms RangeH.Marks.Clock.EtaRows.Tower.normal
#print axioms RangeH.Marks.Clock.EtaRows.Tower.single
#print axioms RangeH.Marks.Clock.EtaRows.dispatch
#print axioms RangeH.Marks.Clock.EtaRows.beginRun
#print axioms RangeH.Marks.Clock.EtaRows.forwardsStep
#print axioms RangeH.Marks.Clock.EtaRows.Piece.rename
#print axioms RangeH.Marks.Clock.EtaRows.Piece.seedTerm
#print axioms RangeH.Marks.Clock.EtaRows.Piece.atTower
#print axioms RangeH.Marks.Clock.EtaRows.Piece.atOpened
#print axioms RangeH.Marks.Clock.EtaRows.Piece.sides
#print axioms RangeH.Marks.Clock.EtaRows.Piece.turn
#print axioms RangeH.Marks.Clock.EtaRows.Piece.inside
#print axioms RangeH.Marks.Clock.EtaRows.Piece.follow
#print axioms RangeH.Marks.Clock.EtaRows.Piece.visits
#print axioms RangeH.Marks.Clock.EtaRows.Tower.stable
#print axioms RangeH.Marks.Clock.EtaRows.Piece.excludes
#print axioms RangeH.Marks.Clock.EtaRows.forwardBound
#print axioms RangeH.Marks.Clock.EtaRows.strictImprovement
#print axioms RangeH.Marks.Clock.EtaRows.Piece.agree
#print axioms RangeH.Marks.Clock.Unshared.forwards
#print axioms RangeH.Marks.Clock.Turns.later
#print axioms RangeH.Marks.Clock.Turns.sameEnd
#print axioms RangeH.Marks.Clock.Turn.eta
#print axioms RangeH.Marks.Clock.Unshared.operators
#print axioms RangeH.Marks.Clock.operatorApprox
#print axioms RangeH.Marks.Clock.OrderedRun.neighbour
#print axioms RangeH.Marks.Clock.OrderedRun.sameOp
#print axioms RangeH.Marks.Clock.ForwardRun.different
#print axioms RangeH.Marks.Clock.ForwardRun.transfer
#print axioms RangeH.Marks.Clock.ForwardTest.pair
#print axioms RangeH.Marks.Clock.Shared.step
#print axioms RangeH.Marks.Clock.Shared.passesOn
#print axioms RangeH.Marks.Clock.Shared.firstRed
#print axioms RangeH.Marks.Clock.Shared.secondRed
#print axioms RangeH.Marks.Clock.Shared.lower
#print axioms RangeH.Marks.Clock.Shared.strict
#print axioms RangeH.Marks.Clock.Shared.required
#print axioms RangeH.Marks.Clock.Events.forwardAt
#print axioms RangeH.Marks.Clock.Events.extractForward
#print axioms RangeH.Marks.Clock.forwardFailure
#print axioms RangeH.Marks.Clock.Events.Kept.chart
#print axioms RangeH.Marks.Clock.Events.Chain.traceBounds
#print axioms RangeH.Marks.Clock.Events.Chart.readOff
#print axioms RangeH.Marks.Clock.Events.Chart.drift
#print axioms RangeH.Marks.Clock.Events.shadowChildrenSame
#print axioms RangeH.Marks.Clock.Events.Chart.demandRows
#print axioms RangeH.Marks.Clock.Events.cannotBypassRed
#print axioms RangeH.Marks.Clock.Events.fillAt
#print axioms RangeH.Marks.Clock.Events.Chart.innerChain
#print axioms RangeH.Marks.Clock.Events.beforeCutRed
#print axioms RangeH.Marks.Clock.Events.chooseDemandRed
#print axioms RangeH.Marks.Clock.Turns.followAbove
#print axioms RangeH.Marks.Clock.Events.Segment.red
#print axioms RangeH.Marks.Clock.Events.Segment.trans
#print axioms RangeH.Marks.Clock.Events.Segment.forward
#print axioms RangeH.Marks.Clock.Events.Segment.backward
#print axioms RangeH.Marks.Clock.Events.Segment.project
#print axioms RangeH.Marks.Clock.Events.Route.red
#print axioms RangeH.Marks.Clock.Events.simple
#print axioms RangeH.Marks.Clock.Events.fullWindow
#print axioms RangeH.Marks.Clock.Events.Window.source
#print axioms RangeH.Marks.Clock.Events.Window.target
#print axioms RangeH.Marks.Clock.Events.Segment.source
#print axioms RangeH.Marks.Clock.Events.Segment.target
#print axioms RangeH.Marks.Clock.Events.Route.window
#print axioms RangeH.Marks.Clock.Sends.above
#print axioms RangeH.Marks.Clock.Events.Segment.run
#print axioms RangeH.Marks.Clock.Events.Segment.fillWith
#print axioms RangeH.Marks.Clock.Events.sendsAt
#print axioms RangeH.Marks.Clock.Events.sendsLater
#print axioms RangeH.Marks.Clock.Pop.raised
#print axioms RangeH.Marks.Clock.Events.Segment.raised
#print axioms RangeH.Marks.Clock.Events.routes
#print axioms RangeH.Marks.Clock.Events.Routes.red
#print axioms RangeH.Marks.Clock.Events.Lands.live
#print axioms RangeH.Marks.Clock.Events.delayed
#print axioms RangeH.Marks.Clock.Events.ReturnsTo.live
#print axioms RangeH.Marks.Clock.Events.ReturnsTo.matchUp
#print axioms RangeH.Marks.Clock.Events.Skip.flex
#print axioms RangeH.Marks.Clock.Events.Flex.body
#print axioms RangeH.Marks.Clock.Events.flexAccessible
#print axioms RangeH.Marks.Clock.Events.leftDelay
#print axioms RangeH.Marks.Clock.Events.rightDelay
#print axioms RangeH.Marks.Clock.Events.ReturnsTo.undo
#print axioms RangeH.Marks.Clock.Events.delayedRight
#print axioms RangeH.Marks.Clock.Events.fromHere
#print axioms RangeH.Marks.Clock.Events.riseEither
#print axioms RangeH.Marks.Clock.Events.atEnd
#print axioms RangeH.Marks.Clock.Events.laterShift
#print axioms RangeH.Marks.Clock.Events.Routes.windows
#print axioms RangeH.Marks.Clock.Events.rawAdjust
#print axioms RangeH.Marks.Clock.Events.adjustFlow
#print axioms RangeH.Marks.Clock.Events.adjustLink
#print axioms RangeH.Marks.Clock.Events.bodyRoute
#print axioms RangeH.Marks.Clock.Events.laterBody
#print axioms RangeH.Marks.Clock.Events.Arms.align
#print axioms RangeH.Marks.Clock.Events.bodyCut
#print axioms RangeH.Marks.Clock.Events.sendEdge
#print axioms RangeH.Marks.Clock.Events.Charge.weaken
#print axioms RangeH.Marks.Clock.Events.sentAt
#print axioms RangeH.Marks.Clock.Events.Descent.flex
#print axioms RangeH.Marks.Clock.Events.extractSent
#print axioms RangeH.Marks.Clock.sentFailure
#print axioms RangeH.Marks.Clock.Tied.sent
#print axioms RangeH.Marks.Clock.Pair.sent
#print axioms RangeH.Marks.Clock.SentBound.separate
#print axioms RangeH.Marks.Clock.Earliest.nextEdge
#print axioms RangeH.Marks.Clock.SeparateReturn.sends
#print axioms RangeH.Marks.Clock.SeparateReturn.operators
#print axioms RangeH.Marks.Clock.OrderedRun.sentOp
#print axioms RangeH.Marks.Clock.SentRun.different
#print axioms RangeH.Marks.Clock.SentRun.transfer
#print axioms RangeH.Marks.Clock.SendTest.pair
#print axioms RangeH.Marks.Clock.SentRun.notDirect
#print axioms RangeH.Marks.Clock.PaddedRows.wrapRen
#print axioms RangeH.Marks.Clock.PaddedRows.wrapSub
#print axioms RangeH.Marks.Clock.PaddedRows.wrapTurn
#print axioms RangeH.Marks.Clock.PaddedRows.iterClosed
#print axioms RangeH.Marks.Clock.PaddedRows.seedClosed
#print axioms RangeH.Marks.Clock.PaddedRows.callClosed
#print axioms RangeH.Marks.Clock.PaddedRows.wrapRed
#print axioms RangeH.Marks.Clock.PaddedRows.iterRed
#print axioms RangeH.Marks.Clock.PaddedRows.seedRed
#print axioms RangeH.Marks.Clock.PaddedRows.callRed
#print axioms RangeH.Marks.Clock.PaddedRows.noTie
#print axioms RangeH.Marks.Clock.PaddedRows.trailFront
#print axioms RangeH.Marks.Clock.PaddedRows.trailRed
#print axioms RangeH.Marks.Clock.PaddedRows.dispatch
#print axioms RangeH.Marks.Clock.PaddedRows.beginRun
#print axioms RangeH.Marks.Clock.PaddedRows.opens
#print axioms RangeH.Marks.Clock.PaddedRows.live
#print axioms RangeH.Marks.Clock.PaddedRows.peel
#print axioms RangeH.Marks.Clock.PaddedRows.finish
#print axioms RangeH.Marks.Clock.PaddedRows.rowLive
#print axioms RangeH.Marks.Clock.PaddedRows.tail
#print axioms RangeH.Marks.Clock.PaddedRows.visit
#print axioms RangeH.Marks.Clock.PaddedRows.enters
#print axioms RangeH.Marks.Clock.PaddedRows.exposes
#print axioms RangeH.Marks.Clock.PaddedRows.noReturn
#print axioms RangeH.Marks.Clock.PaddedRows.rigid
#print axioms RangeH.Marks.Clock.PaddedRows.noMask
#print axioms RangeH.Marks.Clock.PaddedRows.notId
#print axioms RangeH.Marks.Clock.PaddedRows.recover
#print axioms RangeH.Marks.Clock.PaddedRows.required
#print axioms RangeH.Marks.Clock.PaddedRows.entries
#print axioms RangeH.Marks.Clock.PaddedRows.used
#print axioms RangeH.Marks.Clock.PaddedRows.rowActive
#print axioms RangeH.Marks.Clock.PaddedRows.rowDemand
#print axioms RangeH.Marks.Clock.PaddedRows.noLiteral
#print axioms RangeH.Marks.Clock.PaddedRows.oldTest
#print axioms RangeH.Marks.Clock.PaddedRows.selection
#print axioms RangeH.Marks.Clock.PaddedRows.noBound
#print axioms RangeH.Marks.Clock.PaddedRows.exampleClosed
#print axioms RangeH.Marks.Clock.PaddedRows.nested
#print axioms RangeH.Marks.Clock.PaddedRows.Tower.rename
#print axioms RangeH.Marks.Clock.PaddedRows.Tower.remove
#print axioms RangeH.Marks.Clock.PaddedRows.Tower.single
#print axioms RangeH.Marks.Clock.PaddedRows.Piece.rename
#print axioms RangeH.Marks.Clock.PaddedRows.Piece.atTower
#print axioms RangeH.Marks.Clock.PaddedRows.Piece.seedTerm
#print axioms RangeH.Marks.Clock.PaddedRows.Piece.atOpened
#print axioms RangeH.Marks.Clock.PaddedRows.Piece.sides
#print axioms RangeH.Marks.Clock.PaddedRows.Piece.turn
#print axioms RangeH.Marks.Clock.PaddedRows.Piece.inside
#print axioms RangeH.Marks.Clock.PaddedRows.Tower.follow
#print axioms RangeH.Marks.Clock.PaddedRows.Piece.follow
#print axioms RangeH.Marks.Clock.PaddedRows.Piece.positions
#print axioms RangeH.Marks.Clock.PaddedRows.Piece.edge
#print axioms RangeH.Marks.Clock.PaddedRows.bound
#print axioms RangeH.Marks.Clock.PaddedRows.sentBound
#print axioms RangeH.Marks.Clock.PaddedRows.separates
#print axioms RangeH.Marks.Clock.Events.Veil.start
#print axioms RangeH.Marks.Clock.Events.Veil.shift
#print axioms RangeH.Marks.Clock.Events.Veil.red
#print axioms RangeH.Marks.Clock.Events.Veil.spine
#print axioms RangeH.Marks.Clock.Events.Veil.run
#print axioms RangeH.Marks.Clock.Events.Veil.state
#print axioms RangeH.Marks.Clock.Events.anchored
#print axioms RangeH.Marks.Clock.Events.Veil.segment
#print axioms RangeH.Marks.Clock.Events.Lands.eqH
#print axioms RangeH.Marks.Clock.Events.ReturnsTo.base
#print axioms RangeH.Marks.Clock.Events.ReturnsTo.align
#print axioms RangeH.Marks.Clock.Events.ReturnsTo.undoOpen
#print axioms RangeH.Marks.Clock.Events.veiledShift
#print axioms RangeH.Marks.Clock.Events.veiledReadOff
#print axioms RangeH.Marks.Clock.Events.veiledInterleave
#print axioms RangeH.Marks.Clock.PureSend.sends
#print axioms RangeH.Marks.Clock.PureSend.separate
#print axioms RangeH.Marks.Clock.Events.openSent
#print axioms RangeH.Marks.Clock.Events.exposedBodyRoute
#print axioms RangeH.Marks.Clock.Events.veiledLaterBody
#print axioms RangeH.Marks.Clock.Events.VeiledArms.align
#print axioms RangeH.Marks.Clock.Focus.withArgument
#print axioms RangeH.Marks.Clock.Events.ReturnsTo.resolve
#print axioms RangeH.Marks.Clock.Events.DeepCharge.inner
#print axioms RangeH.Marks.Clock.Events.DeepCharge.charge
#print axioms RangeH.Marks.Clock.Events.quietShadow
#print axioms RangeH.Marks.Clock.Events.veiledCut
#print axioms RangeH.Marks.Clock.Events.Veil.body
#print axioms RangeH.Marks.Clock.Events.Veil.children
#print axioms RangeH.Marks.Clock.Events.veiledCommon
#print axioms RangeH.Marks.Clock.Events.Veil.operatorRed
#print axioms RangeH.Marks.Clock.Events.veiledDelayed
#print axioms RangeH.Marks.Clock.Events.veiledEdge
#print axioms RangeH.Marks.Clock.Events.veiledInnerChain
#print axioms RangeH.Marks.Clock.Events.veiledDemandRows
#print axioms RangeH.Marks.Clock.Events.Nest.weaken
#print axioms RangeH.Marks.Clock.Events.veiledAt
#print axioms RangeH.Marks.Clock.Events.extractPure
#print axioms RangeH.Marks.Clock.pureFailure
#print axioms RangeH.Marks.Clock.Deeper.diagonal
#print axioms RangeH.Marks.Clock.Interleaved.crosses
#print axioms RangeH.Marks.Clock.Tied.crosses
#print axioms RangeH.Marks.Clock.Tied.pure
#print axioms RangeH.Marks.Clock.Pair.pure
#print axioms RangeH.Marks.Clock.PureBound.separate
#print axioms RangeH.Marks.Clock.Unshared.pure
#print axioms RangeH.Marks.Clock.Deeper.notDirect
#print axioms RangeH.Marks.Clock.PureTest.sent
#print axioms RangeH.Marks.Clock.PureRun.sent
#print axioms RangeH.Marks.Clock.SentBound.pure
#print axioms RangeH.Marks.Clock.PureRun.deeper
#print axioms RangeH.Marks.Clock.PureRun.notDirect
#print axioms RangeH.Marks.Clock.Inside.extend
#print axioms RangeH.Marks.Clock.SentRun.refineOrTie
#print axioms RangeH.Marks.Clock.sameLength
#print axioms RangeH.Marks.Clock.sameBound
#print axioms RangeH.Marks.Clock.PaddedRows.Piece.pureEdge
#print axioms RangeH.Marks.Clock.PaddedRows.Piece.pureBound
#print axioms RangeH.Marks.Clock.PaddedRows.pureBound
#print axioms RangeH.Marks.Clock.EtaRows.Piece.pureEdge
#print axioms RangeH.Marks.Clock.EtaRows.Piece.pureBound
#print axioms RangeH.Marks.Clock.EtaRows.pureBound
#print axioms RangeH.Marks.Clock.RepackedRows.wrapRen
#print axioms RangeH.Marks.Clock.RepackedRows.wrapSub
#print axioms RangeH.Marks.Clock.RepackedRows.wrapTurn
#print axioms RangeH.Marks.Clock.RepackedRows.iterClosed
#print axioms RangeH.Marks.Clock.RepackedRows.seedClosed
#print axioms RangeH.Marks.Clock.RepackedRows.callClosed
#print axioms RangeH.Marks.Clock.RepackedRows.trailClosed
#print axioms RangeH.Marks.Clock.RepackedRows.iterRed
#print axioms RangeH.Marks.Clock.RepackedRows.trailFront
#print axioms RangeH.Marks.Clock.RepackedRows.dispatch
#print axioms RangeH.Marks.Clock.RepackedRows.beginRun
#print axioms RangeH.Marks.Clock.RepackedRows.opens
#print axioms RangeH.Marks.Clock.RepackedRows.trailOpen
#print axioms RangeH.Marks.Clock.RepackedRows.trailH
#print axioms RangeH.Marks.Clock.RepackedRows.live
#print axioms RangeH.Marks.Clock.RepackedRows.peel
#print axioms RangeH.Marks.Clock.RepackedRows.finish
#print axioms RangeH.Marks.Clock.RepackedRows.rowLive
#print axioms RangeH.Marks.Clock.RepackedRows.tail
#print axioms RangeH.Marks.Clock.RepackedRows.visit
#print axioms RangeH.Marks.Clock.RepackedRows.enters
#print axioms RangeH.Marks.Clock.RepackedRows.noReturn
#print axioms RangeH.Marks.Clock.RepackedRows.rigid
#print axioms RangeH.Marks.Clock.RepackedRows.noMask
#print axioms RangeH.Marks.Clock.RepackedRows.normal
#print axioms RangeH.Marks.Clock.RepackedRows.entryRed
#print axioms RangeH.Marks.Clock.RepackedRows.normalizes
#print axioms RangeH.Marks.Clock.RepackedRows.noTie
#print axioms RangeH.Marks.Clock.RepackedRows.notId
#print axioms RangeH.Marks.Clock.RepackedRows.required
#print axioms RangeH.Marks.Clock.RepackedRows.entries
#print axioms RangeH.Marks.Clock.RepackedRows.used
#print axioms RangeH.Marks.Clock.RepackedRows.proper
#print axioms RangeH.Marks.Clock.RepackedRows.noSend
#print axioms RangeH.Marks.Clock.RepackedRows.test
#print axioms RangeH.Marks.Clock.RepackedRows.selection
#print axioms RangeH.Marks.Clock.RepackedRows.noBound
#print axioms RangeH.Marks.Clock.RepackedRows.nested
#print axioms RangeH.Marks.Clock.RepackedRows.streamClosed
#print axioms RangeH.Marks.Clock.RepackedRows.streamCases
#print axioms RangeH.Marks.Clock.RepackedRows.regenerate
#print axioms RangeH.Marks.Clock.normalBound
#print axioms RangeH.Marks.Clock.RepackedRows.changes
#print axioms RangeH.Marks.Clock.RepackedRows.allReducts
#print axioms RangeH.Marks.Clock.RepackedRows.persists
#print axioms RangeH.Marks.Clock.RepackedRows.develop
#print axioms RangeH.Marks.Clock.RepackedRows.developAll
#print axioms RangeH.Marks.Clock.RepackedRows.staysSmall
#print axioms RangeH.Marks.Clock.RepackedRows.streamFree
#print axioms RangeH.Marks.Clock.RepackedRows.persistentExample
#print axioms RangeH.Marks.Clock.Parts.below
#print axioms RangeH.Marks.Clock.FlatParts.agree
#print axioms RangeH.Marks.Clock.Crosses.edge
#print axioms RangeH.Marks.Clock.Crosses.changes
#print axioms RangeH.Marks.Clock.PureBound.components
#print axioms RangeH.Marks.Clock.ComponentBound.separate
#print axioms RangeH.Marks.Clock.callIntervalCriterion
#print axioms RangeH.Marks.Clock.Crosses.unfinished
#print axioms RangeH.Marks.Clock.Tied.unfinished
#print axioms RangeH.Marks.Clock.Parts.arguments
#print axioms RangeH.Marks.Clock.HasNormal.above
#print axioms RangeH.Marks.Clock.HasNormal.flat
#print axioms RangeH.Marks.Clock.Crosses.column
#print axioms RangeH.Marks.Clock.Tied.column
#print axioms RangeH.Marks.Clock.RepackedRows.entryFlat
#print axioms RangeH.Marks.Clock.RepackedRows.noCrossing
#print axioms RangeH.Marks.Clock.RepackedRows.repeated
#print axioms RangeH.Marks.Clock.RepackedRows.boxRed
#print axioms RangeH.Marks.Clock.RepackedRows.boxApprox
#print axioms RangeH.Marks.Clock.RepackedRows.trailDrop
#print axioms RangeH.Marks.Clock.RepackedRows.boxSol
#print axioms RangeH.Marks.Clock.RepackedRows.decode
#print axioms RangeH.Marks.Clock.RepackedRows.inputLive
#print axioms RangeH.Marks.Clock.RepackedRows.inputClosed
#print axioms RangeH.Marks.Clock.RepackedRows.pointEvent
#print axioms RangeH.Marks.Clock.RepackedRows.inputPure
#print axioms RangeH.Marks.Clock.RepackedRows.inputReverse
#print axioms RangeH.Marks.Clock.RepackedRows.iterDrop
#print axioms RangeH.Marks.Clock.RepackedRows.trailMap
#print axioms RangeH.Marks.Clock.RepackedRows.trailApprox
#print axioms RangeH.Marks.Clock.RepackedRows.Filled.forward
#print axioms RangeH.Marks.Clock.RepackedRows.Filled.backward
#print axioms RangeH.Marks.Clock.RepackedRows.inputReflect
#print axioms RangeH.Marks.Clock.RepackedRows.Filled.repeats
#print axioms RangeH.Marks.Clock.RepackedRows.Repeats.forward
#print axioms RangeH.Marks.Clock.RepackedRows.Repeats.backward
#print axioms RangeH.Marks.Clock.RepackedRows.pointNormal
#print axioms RangeH.Marks.Clock.Crosses.tied
#print axioms RangeH.Marks.Clock.RepackedRows.Repeats.failure
#print axioms RangeH.Marks.Clock.RepackedRows.uniform
#print axioms RangeH.Marks.Clock.RepackedRows.fixedLength
#print axioms RangeH.Marks.Clock.FixedOperator.closed
#print axioms RangeH.Marks.Clock.FixedOperator.normal
#print axioms RangeH.Marks.Clock.FixedOperator.notId
#print axioms RangeH.Marks.Clock.FixedOperator.noSend
#print axioms RangeH.Marks.Clock.FixedOperator.required
#print axioms RangeH.Marks.Clock.FixedOperator.gap
#print axioms RangeH.Marks.Clock.FixedOperator.reduceA
#print axioms RangeH.Marks.Clock.FixedOperator.reduceB
#print axioms RangeH.Marks.Clock.FixedOperator.expose
#print axioms RangeH.Marks.Clock.FixedOperator.recover
#print axioms RangeH.Marks.Clock.FixedOperator.criterion
#print axioms RangeH.Marks.Clock.firstInput
#print axioms RangeH.Marks.Clock.normalSeparate
#print axioms RangeH.Marks.Clock.adjacentNormal
#print axioms RangeH.Marks.Clock.Crosses.gap
#print axioms RangeH.Marks.Clock.adjacentImpossible
#print axioms RangeH.Marks.Clock.RepackedRows.localCriterion
#print axioms RangeH.Marks.Clock.DoubleRows.armSub
#print axioms RangeH.Marks.Clock.DoubleRows.step
#print axioms RangeH.Marks.Clock.DoubleRows.shrink
#print axioms RangeH.Marks.Clock.DoubleRows.decode
#print axioms RangeH.Marks.Clock.DoubleRows.live
#print axioms RangeH.Marks.Clock.DoubleRows.armClosed
#print axioms RangeH.Marks.Clock.DoubleRows.dropArm
#print axioms RangeH.Marks.Clock.DoubleRows.nextCall
#print axioms RangeH.Marks.Clock.DoubleRows.visit
#print axioms RangeH.Marks.Clock.DoubleRows.requiredCall
#print axioms RangeH.Marks.Clock.DoubleRows.repeated
#print axioms RangeH.Marks.Clock.DoubleRows.Both.tied
#print axioms RangeH.Marks.Clock.DoubleRows.atInput
#print axioms RangeH.Marks.Clock.DoubleRows.allLengths
