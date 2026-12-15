import extension.TwoEventJoin
import extension.TwoEventOpen
import extension.TwoEventSupply
import extension.TwoEventDirect
import extension.TwoEventBands
import extension.TwoEventOrder
import extension.TwoEventShift
import extension.TwoEventShallow
import extension.TwoEventWidth
import extension.TwoEventStream
import extension.TwoEventPhase
import extension.TwoEventColumns
import extension.TwoEventWindows
import extension.TwoEventReplay
import extension.TwoEventWeight
import extension.TwoEventWaiver
import extension.TwoEventRoute
import extension.TwoEventCycles
import extension.TwoEventBody
import extension.TwoEventDemand
import extension.TwoEventMinimum
import extension.TwoEventSpines
import extension.TwoEventSwitch
import extension.TwoEventTransfer
import extension.TwoEventWords
import extension.GrowingDemand
import extension.RecurrentLimit
import extension.PaddedTest
import extension.EtaRowsLimit
import extension.DoubleRows

open RangeH RangeH.Tm RangeH.Frontier RangeH.Marks RangeH.Marks.Clock
open RangeH.Marks.Clock.FixedOperator

-- Compare the extracted shape to the forward test with expanded hypotheses.
example (a b z l r : Tm) (_ : Closed a) (_ : Closed b) (_ : Closed z)
    (s : Sol (ap D a)) (_ : Sol (ap D b)) (_ : Sol (ap D z))
    (m : Turns 2 (ap D a) (ap D b)) (p : Red a l) (d : Red b r)
    (h : Shape false l z) (j : Shape false z r) :
    ∃ q w x y u, (q = ident ∨ q = v 0) ∧
      Red a (lam (inst w q)) ∧ Red b (lam (sub (up (push ident v)) w)) ∧
      Red (inst w q) x ∧ Red z (lam u) ∧ Red (sub (up (push ident v)) w) y ∧
      Shape false x u ∧ Shape false u y :=
  TwoEvent.slices s m p d h j

-- The λx.x u alternative can actually occur, including solvability and comparison.
example :
    let a := lam (ap (lam (ap (v 0) (v 1))) ident)
    Closed a ∧ Sol (ap D a) ∧ Turns 2 (ap D a) (ap D ident) ∧ Red a ident := by
  have e : Red (lam (ap (lam (ap (v 0) (v 1))) ident)) ident :=
    ((TwoEvent.feedStep (v 0) ident).trans (.beta _ _)).lam
  exact ⟨by simp [Closed,Bdd,ident],sol_ident.back
    (e.apR.trans ((Red.beta (ap (v 0) ident) ident).trans (.beta _ _))),
    .next (.beta _ _) (.next (.beta _ _) (.nil _)),e⟩

-- The original two growing generators cannot even reach two such calls.
example (c : Bool) (a b : Tm) (i : Inside (Iteration.call (some c) 0) (ap D a))
    (s : Sol (ap D a)) (m : Turns 2 (ap D a) (ap D b)) : False := by
  have ni (x) : ¬ IdentityCall (ap D x) := by
    rintro ⟨_,_,e,d⟩
    cases e
    exact notId d
  have impossible := Iteration.sparse c i (.nil _) m (ni _) (ni _) (.here _ _) (.here _ _)
    (required s) (required (s.fwd m.red))
  cases impossible

-- Even using these examples as payloads in the fixed two-event rows
-- cannot produce strict pairs. The claim is uniform in the length.
example (x t : Tm) (n : Nat)
    (e : (∃ c i, x = Iteration.row (some c) i) ∨ x = EtaRows.call 0 ∨
      x = PaddedRows.call 0 ∨ x = RepackedRows.stream) :
    ¬ DoubleRows.Both (n+1) x t := by
  intro h
  have tie := h.tied (Nat.zero_lt_succ _)
  rcases e with ⟨c,i,rfl⟩|rfl|rfl|rfl
  · exact (Iteration.rowClass c i).2 tie
  · exact EtaRows.noTie tie
  · obtain ⟨_,l,r,d⟩ := tie
    exact d (PaddedRows.separates.2.2.2 _ l r)
  · exact RepackedRows.streamFree tie
#print axioms RangeH.Marks.Clock.TwoEvent.Input.plug
#print axioms RangeH.Marks.Clock.TwoEvent.feedStep
#print axioms RangeH.Marks.Clock.TwoEvent.origin
#print axioms RangeH.Marks.Clock.TwoEvent.unblocked
#print axioms RangeH.Marks.Clock.TwoEvent.body
#print axioms RangeH.Marks.Clock.TwoEvent.refineInterval
#print axioms RangeH.Marks.Clock.TwoEvent.diagonal
#print axioms RangeH.Marks.Clock.TwoEvent.slices

-- Supply I only in the free variable that corresponds to the first
-- argument of W. The second argument is unchanged. No closedness
-- of the observer is needed.
example (w f : Tm) (h : Below (inst w (v 0)) (sub (up (push ident v)) w)) :
    Sol (ap f (sub (push ident (push ident v)) w)) ↔
      Sol (ap f (sub (push ident (push bot v)) w)) := by
  simpa only [TwoEvent.right,inst_up] using TwoEvent.observe f h

-- The transposed slice W(u,I) is genuinely different. With W(u,v)
-- equal to u(v I) the two slices both reduce to u I, although
-- replacing u by Ω destroys convergence at (I,I).
example :
    let w := ap (v 1) (ap (v 0) ident)
    Below (inst w ident) (TwoEvent.right w) ∧ Sol (inst (TwoEvent.right w) ident) ∧
      ¬ Sol (sub (push ident (push bot v)) w) := by
  have red : Red (ap ident ident) ident := .beta _ _
  exact ⟨.eq (red.apR.eqH.trans (H.beta (v 0) (ap (v 0) ident)).symm),
    sol_ident.back ((Red.beta (v 0) (ap ident ident)).trans red),
    fun s => not_sol_bot s.left⟩
#print axioms RangeH.Marks.Clock.TwoEvent.Marked.same
#print axioms RangeH.Marks.Clock.TwoEvent.Marked.opened
#print axioms RangeH.Marks.Clock.TwoEvent.Marked.rename
#print axioms RangeH.Marks.Clock.TwoEvent.Marked.subst
#print axioms RangeH.Marks.Clock.TwoEvent.Marked.plug
#print axioms RangeH.Marks.Clock.TwoEvent.Marked.parallel
#print axioms RangeH.Marks.Clock.TwoEvent.Marked.reduce
#print axioms RangeH.Marks.Clock.TwoEvent.Marked.erase
#print axioms RangeH.Marks.Clock.TwoEvent.Marked.pull
#print axioms RangeH.Marks.Clock.TwoEvent.Marked.transfer
#print axioms RangeH.Marks.Clock.TwoEvent.Marked.advance
#print axioms RangeH.Marks.Clock.TwoEvent.Admits.run
#print axioms RangeH.Marks.Clock.TwoEvent.Admits.erase
#print axioms RangeH.Marks.Clock.TwoEvent.diagonalDemand
#print axioms RangeH.Marks.Clock.TwoEvent.observe

open RangeH.Marks.Clock.TwoEvent.Switch in
example : AntisymmetricH ↔ ∀ f l r, Closed f → Sol (ap f ident) →
    Red (ap f ident) l → Red (ap f (v 0)) r → Shape false l r →
    H (ap D (lam (ap D (lam (ap (v 1) (ap (v 0) (ap f (v 0))))))))
      (ap D (lam (ap (v 0) (inst r bot)))) :=
  TwoEvent.Switch.criterion

#print axioms RangeH.Marks.Clock.TwoEvent.Switch.event
#print axioms RangeH.Marks.Clock.TwoEvent.Switch.first
#print axioms RangeH.Marks.Clock.TwoEvent.Switch.second
#print axioms RangeH.Marks.Clock.TwoEvent.Switch.read
#print axioms RangeH.Marks.Clock.TwoEvent.Switch.start
#print axioms RangeH.Marks.Clock.TwoEvent.Switch.openLower
#print axioms RangeH.Marks.Clock.TwoEvent.Switch.comparison
#print axioms RangeH.Marks.Clock.TwoEvent.Switch.realise
#print axioms RangeH.Marks.Clock.TwoEvent.Switch.criterion

-- A strict forward call with an open certificate on the left would
-- force a literal, indispensable identity after erasing the right input.
example (f l r : Tm) (c : Closed f) (s : Sol (ap f ident))
    (p : Red (ap f (v 0)) l) (q : Red (ap f (v 0)) r)
    (h : Approx (inst l ident) r)
    (bad : ¬ H (ap D (TwoEvent.Switch.A f)) (ap D (lam (ap (v 0) (inst r bot))))) :
    ∃ C, Slot C ∧ inst r bot = C ident ∧ Below (C ident) (C bot) ∧
      ∀ n, ¬ Shape true (passes n (C bot)) (passes n (C ident)) := by
  have v := p.mapSub (s := push ident Tm.v) (r := push ident Tm.v) (fun _ => .refl _)
  rw [sub,c.fixed] at v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,e⟩ := TwoEvent.Switch.realise c s v q h
  obtain ⟨_,_,_,a,_,b,_,_,d,_,w⟩ := TwoEvent.transfer c p q h (fun g => bad (e.mpr g))
  exact ⟨_,a,b,d,fun n t => w ⟨n,t⟩⟩

#print axioms RangeH.Marks.Clock.TwoEvent.Marked.lower
#print axioms RangeH.Marks.Clock.TwoEvent.Marked.pick
#print axioms RangeH.Marks.Clock.TwoEvent.normalTransfer
#print axioms RangeH.Marks.Clock.TwoEvent.transfer
#print axioms RangeH.Marks.Clock.TwoEvent.transferTest

open RangeH.Marks.Clock.TwoEvent.Minimum

-- This consequence quantifies over arbitrary terms, including open ones.
-- The minimum for leaves may differ from the one for all live nodes.
example (forward : Bool) (failure : ¬ FixedOperator.Test forward) :
    ∃ a C f x, Slot C ∧ Sol x ∧
      (∀ u, Shape false u x → Sol u → Shape true u x) ∧
      Shape false a (C (ap f bot)) ∧ Shape false (C (ap f bot)) (C (ap f x)) ∧
      H a (C (ap f x)) ∧ ¬ H a (C (ap f bot)) ∧
      (∀ u, Red (C (ap f x)) u → mass 0 (C (ap f x)) ≤ mass 0 u) ∧
      (∀ y, H x y → mass 0 x ≤ mass 0 y) ∧
      ∀ G b v, Slot G → C (ap f x) = G (ap (lam b) v) →
        ¬ Shape true (G bot) (G (ap (lam b) v)) →
        2 ≤ occurrences 0 b ∧ 2 ≤ mass 0 v := by
  obtain ⟨a,C,f,x,s,w,h,k,_,e⟩ := critical 0 forward failure
  refine ⟨_,_,_,_,s,w.1,fun _ d l => w.2 d l,h.first,h.last,h.equal,h.different,
    fun _ r => k.1.noShrink h r,e,?_⟩
  intro G b v p d live
  rw [d] at h k
  exact k.copies h p live

example (a m : Tm) (C : Tm → Tm) (b x : Tm) (s : Slot C)
    (v : Refined 1 (C (ap (lam b) x))) (h : Bad a m (C (ap (lam b) x)))
    (w : ¬ Twin (C bot) (C (ap (lam b) x))) :
    Sol x ∧ 3 ≤ (occurrences 0 b - 1) * (liveSize x - 1) := by
  rw [← massOne x]
  exact v.redex h s w

#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.massZero
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.massOne
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Bad.live
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Bad.reduct
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Least.noShrink
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Least.support
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.existsLeast
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Cover.single
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Present.live
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Present.shrink
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Least.localSize
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Least.argument
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Refined.redex
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Refined.copies
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.critical

-- The vector descends only when reduction changes live syntax.
example (t u : Tm) (r : Red t u) (h : ¬ Shape true t u) :
    (charges t).length = mass 0 t ∧ charges u < charges t :=
  ⟨charges_length _,(charges_red r).resolve_right (fun k => h k.1)⟩

-- The lexicographic minimum still has the single-argument middle.
example (forward : Bool) (failure : ¬ FixedOperator.Test forward) :
    ∃ a C f x, Slot C ∧ Rigid x ∧ Bad a (C (ap f bot)) (C (ap f x)) ∧
      (∀ y, Red (C (ap f x)) y → (¬ Shape true (C (ap f x)) y) →
        mass 0 (C (ap f x)) < mass 0 y) ∧
      ∀ G b v, Slot G → C (ap f x) = G (ap (lam b) v) →
        ¬ Shape true (G bot) (G (ap (lam b) v)) →
        2 ≤ occurrences 0 b ∧ 2 ≤ mass 0 v ∧ 5 ≤ occurrences 0 b + mass 0 v := by
  obtain ⟨a,C,f,x,s,w,h,_,r,_⟩ := obstruction 0 forward failure
  refine ⟨_,_,_,_,s,w,h,fun _ p d => Nat.lt_of_not_ge (fun e => d (r p e)),?_⟩
  intro G b v p d live
  rw [d] at r
  have k : Present G (ap (lam b) v) := live
  exact (r.localRise p k).leaves (Present.live (C := id) .hole (fun e => k (p.twin e)))

-- Apply the test directly to the two exposed slices.
example (a b z l r : Tm) (_ : Closed a) (_ : Closed b) (_ : Closed z)
    (s : Sol (ap D a)) (_ : Sol (ap D b)) (_ : Sol (ap D z))
    (m : Turns 2 (ap D a) (ap D b)) (p : Red a l) (d : Red b r)
    (h : Shape false l z) (j : Shape false z r) (ne : ¬ H (ap D a) (ap D z)) :
    ∃ x u y, Red a (lam x) ∧ Red z (lam u) ∧ Red b (lam y) ∧
      Shape false x u ∧ Shape false u y ∧ 5 ≤ mass 0 x ∧ 6 ≤ mass 0 u ∧ 7 ≤ mass 0 y := by
  obtain ⟨_,_,_,_,_,_,i,k,v,w,t,g,e⟩ := TwoEvent.slices s m p d h j
  exact ⟨_,_,_,i.trans v.lam,w,k.trans t.lam,g,e,
    exposedSize (forward := true) m (i.trans v.lam) (k.trans t.lam) w g e ne⟩

#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.compareMass
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.raiseMiddle
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.supplyIdentity
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Present.cancel
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Rises.localRise
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Rises.redex
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Rises.leaves
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.charges_length
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.charges_red
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.chooseRising
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.representative
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.obstruction
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.fiveLeaves
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.Bad.seven
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.exposedSize

section
open RangeH.Marks.Clock.TwoEvent.Words

-- Propagate failure of the original test to the two traced arms.
example (forward : Bool) (failure : ¬ FixedOperator.Test forward) :
    ∃ a x y z,
      Trace (name [] a) x ∧ Trace (name [] a) y ∧
      Shape false (raw x) z ∧ Shape false z (raw y) ∧ ¬ H a z ∧
      (∃ s w, Live z s ∧ ¬ Live (raw x) s ∧ At y s w ∧ w ≠ []) ∧
      (∃ s w, Live (raw y) s ∧ ¬ Live z s ∧ At y s w ∧ w ≠ []) ∧
      (∀ s w k, Live (raw y) s → (¬ Live (raw x) s) → At y s w → k ∈ w →
        ∃ b u, b ≠ s ∧ Live (raw x) b ∧ At y b u ∧ k ∈ u) ∧
      ∀ k m, Uses a (name [] a) k → Common z (erase k y) m → (¬ H m (erase k (name [] a))) →
        ∃ s w, Live (erase k x) s ∧ At y s w ∧ k ∈ w := by
  obtain ⟨a,h,_⟩ := smallest forward failure
  obtain ⟨_,l,r,d⟩ := h.1
  obtain ⟨_,z,_,p,b,q,i,j⟩ := sandwich l r
  obtain ⟨e,f⟩ := named a []
  obtain ⟨x,u,rfl⟩ := label p e
  obtain ⟨y,v,rfl⟩ := label q e
  have n : ¬ H a z := fun k => d (k.trans b.eqH.symm)
  have g := fork (t := name [] a) (by rw [e]; exact h) u v i j (by rw [e]; exact n) f
  rw [e] at g
  exact ⟨_,_,_,_,u,v,i,j,n,g⟩

-- (λx.x x) (a b) duplicates the b letter, but the two occurrences
-- of a have different histories because their callers differ.
example :
    let a := ap (lam (ap (v 0) (v 0))) (ap (v 0) (v 1))
    ∃ t, Trace (name [] a) t ∧ raw t = ap (ap (v 0) (v 1)) (ap (v 0) (v 1)) ∧
      At t [false,true] [[true,true]] ∧ At t [true,true] [[true,true]] ∧
      At t [false,false] [[false,false,false],[false,true]] ∧
      At t [true,false] [[true,false,false],[false,true]] := by
  exact ⟨_,.next (.fire (.pair (.atom _ _) (.atom _ _)) (.pair (.atom _ _) (.atom _ _))) (.nil _),
    rfl,.left (.right (.here _ _)),.right (.right (.here _ _)),
    .left (.left (.here _ _)),.right (.left (.here _ _))⟩

end

#print axioms RangeH.Marks.Clock.TwoEvent.Words.named
#print axioms RangeH.Marks.Clock.TwoEvent.Words.pruning
#print axioms RangeH.Marks.Clock.TwoEvent.Words.rawPlug
#print axioms RangeH.Marks.Clock.TwoEvent.Words.erasePlug
#print axioms RangeH.Marks.Clock.TwoEvent.Words.label
#print axioms RangeH.Marks.Clock.TwoEvent.Words.Trace.full
#print axioms RangeH.Marks.Clock.TwoEvent.Words.Trace.plan
#print axioms RangeH.Marks.Clock.TwoEvent.Words.At.named
#print axioms RangeH.Marks.Clock.TwoEvent.Words.Live.sol
#print axioms RangeH.Marks.Clock.TwoEvent.Words.Live.mono
#print axioms RangeH.Marks.Clock.TwoEvent.Words.read
#print axioms RangeH.Marks.Clock.TwoEvent.Words.Uses.blocks
#print axioms RangeH.Marks.Clock.TwoEvent.Words.usesIff
#print axioms RangeH.Marks.Clock.TwoEvent.Words.Strict.minimize
#print axioms RangeH.Marks.Clock.TwoEvent.Words.strictPair
#print axioms RangeH.Marks.Clock.TwoEvent.Words.covers
#print axioms RangeH.Marks.Clock.TwoEvent.Words.fromSource
#print axioms RangeH.Marks.Clock.TwoEvent.Words.repeats
#print axioms RangeH.Marks.Clock.TwoEvent.Words.twoLayers
#print axioms RangeH.Marks.Clock.TwoEvent.Words.smallest
#print axioms RangeH.Marks.Clock.TwoEvent.Words.Smallest.minimal
#print axioms RangeH.Marks.Clock.TwoEvent.Words.Trace.eqH
#print axioms RangeH.Marks.Clock.TwoEvent.Words.Trace.deleted
#print axioms RangeH.Marks.Clock.TwoEvent.Words.letterTest
#print axioms RangeH.Marks.Clock.TwoEvent.Words.fork

section
open RangeH.Marks.Clock.TwoEvent.Cycles

-- Any recursive expansion F x →* F (F (F x)) forces divergence.
-- Even fitting below the expansion suffices. F may be open.
example (f l : Tm) (p : Red (ap f (v 0)) l)
    (q : Shape false l (ap f (ap f (ap f (v 0))))) :
    ¬ Sol (ap f (v 0)) := by
  intro h
  cases argument h p q

-- The shapes between the diagonal body and a refilling of
-- any earlier term on its reduction are all two-sided.
example (w t x u y c d : Tm) (_ : Red (inst w (v 0)) t) (q : Red t x)
    (i : Shape false x u) (j : Shape false u y)
    (e : Red y c) (k : Shape false c d) (f : Instance 0 t d) :
    Shape true t x ∧ Shape true x u ∧ Shape true u y :=
  interval q i j ((Walk.beta e).trans ((Walk.fill k).trans (.general f)))

-- Test failure, including its original hypotheses, excludes a
-- generalized route back on every one of the exposed intervals.
example (a b z l r : Tm) (_ : Closed a) (_ : Closed b) (_ : Closed z)
    (s : Sol (ap D a)) (_ : Sol (ap D b)) (_ : Sol (ap D z))
    (m : Turns 2 (ap D a) (ap D b)) (p : Red a l) (d : Red b r)
    (h : Shape false l z) (j : Shape false z r) (bad : ¬ H (ap D a) (ap D z)) :
    ∃ q w x y u, (q = ident ∨ q = v 0) ∧
      Red a (lam (inst w q)) ∧ Red b (lam (TwoEvent.right w)) ∧
      Red (inst w q) x ∧ Red z (lam u) ∧ Red (TwoEvent.right w) y ∧
      Shape false x u ∧ Shape false u y ∧ ¬ Walk y x ∧
      ¬ Walk (inst y ident) (inst x ident) ∧
      (q = v 0 → ¬ Walk y (TwoEvent.right w)) := by
  obtain ⟨q,w,x,y,u,k,t,bb,v,g,f,i,r⟩ := TwoEvent.slices s m p d h j
  have e := obstruction (t.trans v.lam) g i r bad
  refine ⟨_,_,_,_,_,k,t,bb,v,g,f,i,r,e.1,e.2,?_⟩
  rintro rfl b
  have l := (diagonalInterval v i r b).2.1
  exact bad ((t.trans v.lam).apR.eqH.trans
    ((H.app (.refl _) (.abs l.eqH)).trans g.apR.eqH.symm))

end

#print axioms RangeH.Marks.Clock.TwoEvent.Cycles.Instance.refl
#print axioms RangeH.Marks.Clock.TwoEvent.Cycles.Instance.supply
#print axioms RangeH.Marks.Clock.TwoEvent.Cycles.Walk.sol
#print axioms RangeH.Marks.Clock.TwoEvent.Cycles.Walk.falls
#print axioms RangeH.Marks.Clock.TwoEvent.Cycles.rigid
#print axioms RangeH.Marks.Clock.TwoEvent.Cycles.interval
#print axioms RangeH.Marks.Clock.TwoEvent.Cycles.self
#print axioms RangeH.Marks.Clock.TwoEvent.Cycles.argument
#print axioms RangeH.Marks.Clock.TwoEvent.Cycles.diagonalInterval
#print axioms RangeH.Marks.Clock.TwoEvent.Cycles.obstruction

section
open TwoEvent.History

example (forward : Bool) (a b z l r : Tm) (_ : Closed a) (_ : Closed b) (_ : Closed z)
    (_ : Sol (ap D a)) (_ : Sol (ap D b)) (_ : Sol (ap D z))
    (h : if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a))
    (p : Red a l) (q : Red b r) (i : Shape false l z) (j : Shape false z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    let s := if forward then ap D a else ap D b
    ∃ P Q u v, Trip P (name 0 s) u ∧ Trip Q (name 0 s) v ∧
      u.raw = ap D r ∧ v.raw = ap D l ∧ Match (Forced v u) v u ∧
      ∀ m, ∃ x y d t, Inside s x.raw ∧ Inside s y.raw ∧
        Inside (ap D r) d.raw ∧ Inside (ap D l) t.raw ∧
        Match Eq x y ∧ Trip P x d ∧ Trip Q y t ∧ Match (Forced v u) t d ∧
        (¬ ∀ w, Shape false t.raw w → Shape false w d.raw → H t.raw w) ∧ Sol x.raw ∧
        ∃ rs ps qs h, Tape x rs ∧ Tape y rs ∧ Tape t ps ∧ Tape d qs ∧
          Pairs (Forced v u) ps qs ∧ Delete Q rs ps ∧ Delete P rs qs ∧
          h ∈ rs ∧ (∃ p ∈ P, Path (Edge ps qs) p h) ∧
          (∃ q ∈ Q, Path (Edge ps qs) h q) ∧ m ≤ h.count 2 ∧ m ≤ h.length := by
  obtain ⟨P,Q,u,v,f,g,e,l,k,j⟩ := original (forward := forward) h p q i j bad
  refine ⟨_,_,_,_,f,g,e,l,k,fun m => ?_⟩
  obtain ⟨_,_,_,_,i₁,i₂,i₃,i₄,x,y,w,r,n,s,_,_,_,_,a,b,c,d,e,f,g,t,⟨j,l⟩,k⟩ := j m
  exact ⟨_,_,_,_,i₁,i₂,i₃,i₄,x,y,w,r,n,s,_,_,_,_,a,b,c,d,e,f,g,t,j,l,k,Nat.le_trans k (Operand.size _)⟩

example {x a b : TwoEvent.History.L} {P Q : List Word} (f g : Nat → Nat)
    (pos : 1 ≤ f 2 + g 2) (p : Trip P x a) (q : Trip Q x b)
    (k : Match (fun s t => (s.map f).sum ≤ (t.map f).sum ∧ (t.map g).sum ≤ (s.map g).sum) b a)
    (l : Match Eq x x) (z : Tm) (u : Shape false b.raw z) (v : Shape false z a.raw) :
    H b.raw z :=
  charged pos l p q k .interval z u v
end

#print axioms RangeH.Marks.Clock.TwoEvent.History.Pop.shadow
#print axioms RangeH.Marks.Clock.TwoEvent.History.Pop.turn
#print axioms RangeH.Marks.Clock.TwoEvent.History.Pop.unique
#print axioms RangeH.Marks.Clock.TwoEvent.History.labelTurn
#print axioms RangeH.Marks.Clock.TwoEvent.History.Trip.raw
#print axioms RangeH.Marks.Clock.TwoEvent.History.Trip.mono
#print axioms RangeH.Marks.Clock.TwoEvent.History.Trip.label
#print axioms RangeH.Marks.Clock.TwoEvent.History.Trip.abs
#print axioms RangeH.Marks.Clock.TwoEvent.History.Trip.projectEvent
#print axioms RangeH.Marks.Clock.TwoEvent.History.noTurn
#print axioms RangeH.Marks.Clock.TwoEvent.History.Trip.finish
#print axioms RangeH.Marks.Clock.TwoEvent.History.Trip.var
#print axioms RangeH.Marks.Clock.TwoEvent.History.closedEq
#print axioms RangeH.Marks.Clock.TwoEvent.History.Match.raw
#print axioms RangeH.Marks.Clock.TwoEvent.History.Match.pop
#print axioms RangeH.Marks.Clock.TwoEvent.History.tapeExists
#print axioms RangeH.Marks.Clock.TwoEvent.History.Tape.sublist
#print axioms RangeH.Marks.Clock.TwoEvent.History.Tape.matching
#print axioms RangeH.Marks.Clock.TwoEvent.History.Pairs.same
#print axioms RangeH.Marks.Clock.TwoEvent.History.Pairs.edges
#print axioms RangeH.Marks.Clock.TwoEvent.History.Path.tail
#print axioms RangeH.Marks.Clock.TwoEvent.History.Start.turns
#print axioms RangeH.Marks.Clock.TwoEvent.History.Start.path
#print axioms RangeH.Marks.Clock.TwoEvent.History.Start.matched
#print axioms RangeH.Marks.Clock.TwoEvent.History.cuts
#print axioms RangeH.Marks.Clock.TwoEvent.History.excursion
#print axioms RangeH.Marks.Clock.TwoEvent.History.forcedClosed
#print axioms RangeH.Marks.Clock.TwoEvent.History.forcedMatch
#print axioms RangeH.Marks.Clock.TwoEvent.History.name.raw
#print axioms RangeH.Marks.Clock.TwoEvent.History.name.matching
#print axioms RangeH.Marks.Clock.TwoEvent.History.interval
#print axioms RangeH.Marks.Clock.TwoEvent.History.original
#print axioms RangeH.Marks.Clock.TwoEvent.History.bounded
#print axioms RangeH.Marks.Clock.TwoEvent.History.weightClosed
#print axioms RangeH.Marks.Clock.TwoEvent.History.weighted
#print axioms RangeH.Marks.Clock.TwoEvent.History.catAssoc
#print axioms RangeH.Marks.Clock.TwoEvent.History.riseZero
#print axioms RangeH.Marks.Clock.TwoEvent.History.riseRise
#print axioms RangeH.Marks.Clock.TwoEvent.History.liftRise
#print axioms RangeH.Marks.Clock.TwoEvent.History.liftId
#print axioms RangeH.Marks.Clock.TwoEvent.History.liftLift
#print axioms RangeH.Marks.Clock.TwoEvent.History.liftFire
#print axioms RangeH.Marks.Clock.TwoEvent.History.fillFire
#print axioms RangeH.Marks.Clock.TwoEvent.History.Operand.safe
#print axioms RangeH.Marks.Clock.TwoEvent.History.Operand.path
#print axioms RangeH.Marks.Clock.TwoEvent.History.Operand.size
#print axioms RangeH.Marks.Clock.TwoEvent.History.counted
#print axioms RangeH.Marks.Clock.TwoEvent.History.charged

namespace RangeH.Marks.Clock.TwoEvent.History.Examples
open Frontier

private def I (n : Nat) := L.lam (base [n]) (.v (base [2*n-3]) 0)
private def s := L.ap (base [4]) (I 5) (.ap (base [6]) (I 9) (I 10))
private def lo := L.ap ⟨[4,0,5,1,7,2,5,3,6],1,by decide⟩ (I 9) (I 10)
private def hi := L.ap (base [4]) (I 5) (.lam ⟨[6,0,9,1,15,2,9,3,10],1,by decide⟩ (.v (base [17]) 0))

-- On I (I I), reducing opposite redexes defeats every additive
-- certificate already on the first match. The fork joins in one step.
example :
    s = name 0 (.ap ident (.ap ident ident)) ∧
    Trip [[5]] s lo ∧ Trip [[9]] s hi ∧
    (∃ t, Pop lo [9] t ∧ Pop hi [5] t) ∧ lo.raw = hi.raw ∧ (∀ f g, Match (Weights f g) lo hi → f 2 + g 2 = 0) := by
  refine ⟨rfl,?_,?_,?_,rfl,?_⟩
  · exact .step (.beta (by decide) (.var _ _)
      (.app (.abs (.var _ _)) (.abs (.var _ _)))) (.refl _)
  · exact .step (.app (.abs (.var _ _))
      (.beta (by decide) (.var _ _) (.abs (.var _ _)))) (.refl _)
  · exact ⟨_,.beta ..,.beta ..⟩
  intro f g h
  have live : Sol lo.raw := sol_ident.back (show Red (.ap ident ident) ident from .beta _ _)
  unfold lo hi I at *
  cases h with
  | erase n => exact (n live).elim
  | app e _ a =>
    cases a with
    | erase n => exact (n sol_ident).elim
    | abs d _ =>
      have t := e.1
      have k := d.2
      simp [cost,base] at t k
      omega


private def drop := L.ap (base [4])
  (.lam (base [5]) (.ap (base [7]) (.lam (base [11]) (I 19)) (I 12))) (I 6)
private def left := L.ap ⟨[4,0,5,1,7],1,by decide⟩ (.lam (base [11]) (I 19)) (I 12)
private def right := L.ap (base [4])
  (.lam (base [5]) (.lam ⟨[7,0,11,1,19],1,by decide⟩ (.v (base [35]) 0))) (I 6)

-- On E (E I), E x = (λ_.x) I, both reductions add only result
-- brackets. All-symbol positivity fails, operand positivity works.
example :
    drop = name 0 (.ap (.lam (.ap (.lam ident) ident)) ident) ∧
    Trip [[5]] drop left ∧ Trip [[11]] drop right ∧
    (∀ f g, Match (Weights f g) left right → f 0 + g 0 = 0) ∧
    Match (Weights (fun i => if i = 2 then 1 else 0) (fun _ => 0)) left right := by
  refine ⟨rfl,?_,?_,?_,?_⟩
  · exact .step (.beta (by decide)
      (.app (.abs (.abs (.var _ _))) (.abs (.var _ _))) (.abs (.var _ _))) (.refl _)
  · exact .step (.app (.abs (.beta (by decide) (.abs (.var _ _))
      (.abs (.var _ _)))) (.abs (.var _ _))) (.refl _)
  · intro f g h
    have live : Sol left.raw :=
      sol_ident.back (show Red (.ap (.lam ident) ident) ident from .beta _ _)
    unfold left right I at *
    cases h with
    | erase n => exact (n live).elim
    | app e a _ =>
      cases a with
      | erase n => exact (n live.left).elim
      | abs _ d =>
        cases d with
        | erase n => exact (n sol_ident).elim
        | abs d _ =>
          have t := e.1
          have k := d.2
          simp [cost,base] at t k
          omega
  · unfold left right I
    exact .app (by constructor <;> decide)
      (.abs (by constructor <;> decide) (.abs (by constructor <;> decide)
        (.var _ (by constructor <;> decide))))
      (.abs (by constructor <;> decide) (.var _ (by constructor <;> decide)))

end RangeH.Marks.Clock.TwoEvent.History.Examples

section
open TwoEvent.History

example (d e u w : Tm) (l : Shape false d e) (p : Red d u) (q : Red e w)
    (r : Shape false w u) (c : Dispensable d u ∨ Dispensable e w) :
    (∃ n, Shape true (passes n d) (passes n e)) ∧
    (∃ n, Shape true (passes n w) (passes n u)) := oneArm l p q r c

example (forward : Bool) (a b z l r : Tm) (_ : Closed a) (_ : Closed b) (_ : Closed z)
    (_ : Sol (ap D a)) (_ : Sol (ap D b)) (_ : Sol (ap D z))
    (h : if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a))
    (p : Red a l) (q : Red b r) (i : Shape false l z) (j : Shape false z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    ¬ (if forward then Dispensable a l else Dispensable b r) := by
  intro c
  apply bad
  apply early (forward := forward) h p q i j
  cases forward <;> exact Dispensable.context c (.right D .hole)

namespace CheckPadding
open Iteration RangeH.Marks.Thunk

private theorem both {f g a b} (h : Dispensable f g) (k : Dispensable a b) :
    Dispensable (ap f a) (ap g b) :=
  (h.context (.left .hole _)).chain (k.context (.right _ .hole))

-- On the "uses" side take the outer step before erasing the argument.
private theorem strip (b t) : Dispensable (pad (some b) t) t := by
  cases b with
  | false =>
    exact ((Dispensable.drop ident (delay t)).context (.left .hole ident)).chain
      (.drop _ _)
  | true =>
    let body := ap (delay (wk t)) (v 0)
    have h (x : Tm) : inst body x = wrap x t := by
      unfold body inst
      rw [sub,subDelay,← inst,inst_wk]; rfl
    have d := Paired.beta (pairRefl (.refl false (wk t))) (pairRefl (blank ident))
    rw [inst_wk,inst_wk] at d
    have p := Paired.beta (pairRefl (.refl false body)) (pairRefl (blank ident))
    rw [h,h] at p
    have g := Dispensable.atSlot .hole body ident (p.sync.mpr (d.sync.mpr (.refl _)))
    rw [h] at g
    exact g.chain (.drop _ _)

private theorem seedStep (b) : Dispensable (seed (some b)) (seed none) :=
  (strip b (ap (wk (v 1)) (v 0))).context
    (.abs (.abs (.abs (.right _ (.right _ (.right _ (.abs .hole)))))))

private theorem iterStep (b n) : Dispensable (iter (some b) n) (iter none n) := by
  induction n with
  | zero => exact .nil _
  | succ n h =>
    have k : Dispensable (wk (iter (some b) n)) (wk (iter none n)) := by
      unfold wk; rw [(iterClosed ..).weak _,(iterClosed ..).weak _]; exact h
    exact ((strip b _).chain (both k (.nil _))).context (.abs .hole)

private theorem rowStep (b n) : Dispensable (row (some b) n) (row none n) :=
  both (iterStep ..) (both
    (both (both (iterStep ..) (seedStep _)) (seedStep _)) (iterStep ..))

-- Arbitrary surrounding binders and a completely unrestricted second path.
example {C} (s : Slot C) (b n) (t z : Tm) (p : Red (C (row (some b) n)) t)
    (i : Shape false (C (row none n)) z) (j : Shape false z t) :
    H (C (row (some b) n)) z :=
  oneArmInterval p ((rowStep b n).context s).red i j (.inr ((rowStep b n).context s))

end CheckPadding
end
#print axioms RangeH.Marks.Clock.TwoEvent.History.projectFill
#print axioms RangeH.Marks.Clock.TwoEvent.History.rawFire
#print axioms RangeH.Marks.Clock.TwoEvent.History.rawRise
#print axioms RangeH.Marks.Clock.TwoEvent.History.rawLift
#print axioms RangeH.Marks.Clock.TwoEvent.History.Batch.refl
#print axioms RangeH.Marks.Clock.TwoEvent.History.Batch.mono
#print axioms RangeH.Marks.Clock.TwoEvent.History.Match.fired
#print axioms RangeH.Marks.Clock.TwoEvent.History.chargeCap
#print axioms RangeH.Marks.Clock.TwoEvent.History.develop.raw
#print axioms RangeH.Marks.Clock.TwoEvent.History.repeatD.raw
#print axioms RangeH.Marks.Clock.TwoEvent.History.Trip.concat
#print axioms RangeH.Marks.Clock.TwoEvent.History.Trip.develops
#print axioms RangeH.Marks.Clock.TwoEvent.History.Match.develop
#print axioms RangeH.Marks.Clock.TwoEvent.History.Match.repeated
#print axioms RangeH.Marks.Clock.TwoEvent.History.screen
#print axioms RangeH.Marks.Clock.TwoEvent.History.Light.raw
#print axioms RangeH.Marks.Clock.TwoEvent.History.Light.down
#print axioms RangeH.Marks.Clock.TwoEvent.History.spared
#print axioms RangeH.Marks.Clock.TwoEvent.History.Light.raise
#print axioms RangeH.Marks.Clock.TwoEvent.History.Light.lift
#print axioms RangeH.Marks.Clock.TwoEvent.History.Light.subst
#print axioms RangeH.Marks.Clock.TwoEvent.History.Light.fired
#print axioms RangeH.Marks.Clock.TwoEvent.History.Clip.slot
#print axioms RangeH.Marks.Clock.TwoEvent.History.Clip.raw
#print axioms RangeH.Marks.Clock.TwoEvent.History.Clip.follow
#print axioms RangeH.Marks.Clock.TwoEvent.History.Clip.spares
#print axioms RangeH.Marks.Clock.TwoEvent.History.Dispensable.red
#print axioms RangeH.Marks.Clock.TwoEvent.History.Dispensable.atSlot
#print axioms RangeH.Marks.Clock.TwoEvent.History.Dispensable.track
#print axioms RangeH.Marks.Clock.TwoEvent.History.name.spare
#print axioms RangeH.Marks.Clock.TwoEvent.History.oneArm
#print axioms RangeH.Marks.Clock.TwoEvent.History.oneArmInterval
#print axioms RangeH.Marks.Clock.TwoEvent.History.Dispensable.chain
#print axioms RangeH.Marks.Clock.TwoEvent.History.Dispensable.context
#print axioms RangeH.Marks.Clock.TwoEvent.History.Dispensable.drop
#print axioms RangeH.Marks.Clock.TwoEvent.History.early

section
open TwoEvent.Growth TwoEvent.Minimum

example {x y t u} {ps qs : List Contraction}
    (l : Shape false x y) (p : Serial x ps t) (q : Serial y qs u)
    (r : Shape false u t) (bad : ¬ (Sync x y ∧ Sync u t)) :
    (∃ c ∈ ps, ∃ s d a, Red (sub (up s) c.body) d ∧ Red (sub s c.arg) a ∧ Sol (ap (lam d) a) ∧
      mass 0 (ap (lam d) a) < mass 0 (inst d a)) ∧
    (∃ c ∈ qs, ∃ s d a, Red (sub (up s) c.body) d ∧ Red (sub s c.arg) a ∧ Sol (ap (lam d) a) ∧
      2 ≤ occurrences 0 d ∧ 2 ≤ mass 0 a ∧ 5 ≤ occurrences 0 d + mass 0 a) := by
  obtain ⟨⟨_,e,_,_,⟨_,i,j⟩,k⟩,⟨_,w,h⟩⟩ := TwoEvent.Growth.trace l p q r bad
  exact ⟨⟨_,e,_,_,_,i,j,k⟩,⟨_,w,h.instance⟩⟩

example (forward : Bool) (a b z l r : Tm) (_ : Closed a) (_ : Closed b) (_ : Closed z)
    (_ : Sol (ap D a)) (_ : Sol (ap D b)) (_ : Sol (ap D z))
    (h : if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a))
    (p : Red a l) (q : Red b r) (i : Shape false l z) (j : Shape false z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    ∃ a' b' d l' z' r', Red a a' ∧ Red b b' ∧
      (if forward then a' = lam d ∧ inst d ident = ap D b'
        else b' = lam d ∧ inst d ident = ap D a') ∧
      Red a' l' ∧ Red z z' ∧ Red b' r' ∧ Shape false l' z' ∧ Shape false z' r' ∧
      (¬ H (ap D a') (ap D z')) ∧
      (∀ ps, Serial a' ps l' → ∃ c ∈ ps, Potential c.body c.arg) ∧
      (∀ ps, Serial b' ps r' → ∃ c ∈ ps, Potential c.body c.arg) :=
  refineBoth (forward := forward) h p q i j bad

namespace CheckGrowth
open Iteration RangeH.Marks.Thunk

private theorem erase (t a : Tm) : limited.Path (wrap a t) t := by
  have p := (show limited.Dev (wrap a t) (inst (wk t) a) from
    .beta (unused a t) (.refl _ _) (.refl _ _)).path
  rwa [inst_wk] at p

private theorem padStep (c t) : limited.Path (pad c t) t := by
  cases c with
  | none => exact .nil _
  | some b =>
    cases b with
    | true =>
      have p := Context.path (Context.abs .hole) (erase (wk t) (v 0))
      exact (p.app (.nil ident)).trans (erase t ident)
    | false => exact ((erase (delay t) ident).app (.nil _)).trans (erase t ident)

private theorem iterI (c n) : limited.Path (iter c n) ident := by
  induction n with
  | zero => exact .nil _
  | succ n h =>
    have k : limited.Path (wk (iter c n)) ident := by
      unfold wk; rw [(iterClosed ..).weak _]; exact h
    have j : limited.Path (ap ident (v 0)) (v 0) :=
      .next (.beta (TwoEvent.Growth.identity _) (.refl _ _) (.refl _ _)) (.nil _)
    exact Context.path (Context.abs .hole) ((padStep c _).trans ((k.app (.nil _)).trans j))

-- The application can return its argument even when that argument is
-- indispensable. This works at every row and in any enclosing context.
example (C : Context) (c n) (a z t : Tm)
    (p : Red (C.atTerm (ap (iter c n) a)) t)
    (i : Shape false (C.atTerm a) z) (j : Shape false z t) :
    H (C.atTerm a) z := by
  have k : limited.Path (ap (iter c n) a) a :=
    ((iterI ..).app (.nil _)).trans
      (.next (.beta (TwoEvent.Growth.identity _) (.refl _ _) (.refl _ _)) (.nil _))
  have d := C.path k
  exact ((restrictions (.refl _ _) p d.red (approxTrans i j) (.inr d)).2.interval i j).eqH

end CheckGrowth
end

#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.subBound
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.chooseNat
#print axioms RangeH.Marks.Clock.TwoEvent.Minimum.chooseList
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.Nonincreasing.dev
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.Nonincreasing.path
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.larger
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.single
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.Grows.count
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.Potential.instance
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.down
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.nonincreasing
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.restrictions
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.trace
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.supply
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.feed
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.identity
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.unused
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.crossing
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.needs
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.earlier
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.exposed
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.slices
#print axioms RangeH.Marks.Clock.TwoEvent.Growth.refineBoth

section
open TwoEvent.Sites

-- The two paths have opposite permissions for changing an instance.
example {x m y w} {ps qs : List Contraction} (p : Serial w ps x) (q : Serial w qs y)
    (l : Shape false x m) (r : Shape false m y) (e : ¬ H x m) :
    (∃ c ∈ ps, ∃ s f a g b u, Red (sub (up s) c.body) f ∧ Red (sub s c.arg) a ∧
      Shape false g f ∧ Shape false b a ∧ Sol (ap (lam c.body) c.arg) ∧
      Tied (inst g b) ∧ Child (inst g b) u ∧ Tied u ∧
      ∃ t v z w, (fromList true ps).Path u t ∧ Shape false v z ∧ Shape false z t ∧
        ¬ H t z ∧ Red v w ∧ (fromList true ps).Path t w) ∧
    (∃ c ∈ qs, ∃ s f a g b u, Red (sub (up s) c.body) f ∧ Red (sub s c.arg) a ∧
      Shape false f g ∧ Shape false a b ∧ Sol (ap (lam c.body) c.arg) ∧
      Tied (inst g b) ∧ Child (inst g b) u ∧ Tied u ∧
      ∃ t v z w, (fromList false qs).Path u t ∧ Shape false t z ∧ Shape false z v ∧
        ¬ H t z ∧ (fromList false qs).Path t w ∧ Red v w) := by
  obtain ⟨a,b⟩ := both p q l r e
  constructor
  · obtain ⟨_,d,_,_,_,⟨h,_,_,⟨_,i,j⟩,f,g⟩,_,_,k,c,t,_,v,_,_,_,z,w,u⟩ := again a
    exact ⟨_,d,_,_,_,_,_,_,i,j,f,g,h (k.live.back (.beta _ _)),k,c,t,
      _,_,_,_,v,z.last,z.first,z.strict,u,w⟩
  obtain ⟨_,d,_,_,_,⟨h,_,_,⟨_,i,j⟩,f,g⟩,_,_,k,c,t,_,v,_,_,_,z,w,u⟩ := again b
  exact ⟨_,d,_,_,_,_,_,_,i,j,f,g,h (k.live.back (.beta _ _)),k,c,t,
    _,_,_,_,v,z.first,z.last,z.strict,w,u⟩

example {d h u} (k : Leads d h u) (c n) :
    (¬ H u (Iteration.call c n)) ∧ (¬ H u (RepackedRows.call n)) ∧
    (¬ H u RepackedRows.stream) :=
  ⟨fun e => Iteration.noTie none (k.tied.congr (e.trans (Iteration.callRed c n).eqH)),
    fun e => RepackedRows.noTie n (k.tied.congr e),
    fun e => RepackedRows.streamFree (k.tied.congr e)⟩

end

#print axioms RangeH.Marks.Clock.TwoEvent.Sites.Problem.leads
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.Leads.back
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.Gap.tied
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.Leads.tied
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.Gap.slide
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.Gap.descend
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.positive
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.Child.less
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.Route.endpoints
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.Route.trans
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.Site.leads
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.Leads.find
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.Leads.repeatSite
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.copied
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.given
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.fork
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.mirror
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.again
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.both
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.slices
#print axioms RangeH.Marks.Clock.TwoEvent.Sites.backward
#print axioms RangeH.Marks.Clock.TwoEvent.History.blendClosed
#print axioms RangeH.Marks.Clock.TwoEvent.History.noPeak
#print axioms RangeH.Marks.Clock.TwoEvent.History.blendCap
#print axioms RangeH.Marks.Clock.TwoEvent.History.convex
#print axioms RangeH.Marks.Clock.TwoEvent.History.Batch.square
#print axioms RangeH.Marks.Clock.TwoEvent.History.Trip.square
#print axioms RangeH.Marks.Clock.TwoEvent.History.Batch.follow
#print axioms RangeH.Marks.Clock.TwoEvent.History.Trip.follow
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.closed
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.plain
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.common
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.total
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.record
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.row
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.Row.matches
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.Row.agree
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.acrossClosed
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.extendClosed
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.Row.advance
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.test
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.windowClosed
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.windows

#print axioms RangeH.Marks.Clock.TwoEvent.History.Batch.raw
#print axioms RangeH.Marks.Clock.TwoEvent.History.Batch.fired

section
open TwoEvent.History TwoEvent.History.Grid
example (forward : Bool) (a b z l r : Tm) (_ : Closed a) (_ : Closed b) (_ : Closed z)
    (_ : Sol (ap D a)) (_ : Sol (ap D b)) (_ : Sol (ap D z))
    (h : if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a))
    (p : Red a l) (q : Red b r) (i : Shape false l z) (j : Shape false z r)
    (bad : ¬ H (ap D a) (ap D z)) (n : Nat) :
    ∃ x y u v m, x.raw = ap D l ∧ y.raw = ap D r ∧ Rows (n+1) x y (ap D z) u v m ∧
      Red (ap D l) u.raw ∧ Red (ap D z) m ∧ Shape false u.raw m ∧ Shape false m v.raw ∧
      (¬ H u.raw m) ∧ ∀ t, Match Eq t u → Sync t.raw u.raw → ∀ k : Nat → Nat, 1 ≤ k 2 →
        ∃ p q, Seen t v p q ∧ Window (Forced x y) n (lower p) (upper p) ∧
          Window (Forced x y) n (lower q) (upper q) ∧ upper p = lower q ∧
          cost k (lower p) + cost k (upper q) < 2 * cost k (upper p) := by
  obtain ⟨_,_,y,x,f,g,e,d,k,_⟩ := original (forward := forward) h p q i j bad
  have a : Shape false x.raw (ap D z) := by rw [d]; exact .app (.refl _ _) i
  have b : Shape false (ap D z) y.raw := by rw [e]; exact .app (.refl _ _) j
  have c : ¬ H x.raw (ap D z) := by rw [d]; exact fun t => bad (p.apR.eqH.trans t)
  obtain ⟨_,_,_,s,t,o,m,l,w,_,r⟩ := windows (forcedClosed x y) k g f a b c n
  refine ⟨x,y,_,_,_,d,e,s,d ▸ t,o,m,l,w,fun u g h k j => ?_⟩
  obtain ⟨_,_,i,⟨d,e,l⟩,v⟩ := r u g h k j
  exact ⟨_,_,i,d,e,l,v⟩

end
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.Eliminate.combine
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.Eliminate.simultaneous
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.excessLinear
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.balance
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.readCost
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.readTwo
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.overlapAt
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.triple
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.adjacent
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.consecutive
#print axioms RangeH.Marks.Clock.TwoEvent.History.Grid.columns

section
open TwoEvent.History TwoEvent.History.Grid

-- One list, independent of both the prices and the interior index.
example {x y t : TwoEvent.History.L} {P Q : List Word} {z}
    (p : Trip P t x) (q : Trip Q t y) (i : Shape false x.raw z)
    (j : Shape false z y.raw) (bad : ¬ H x.raw z) (n : Nat) :
    ∃ b a m, Rows (n+1) x y z b a m ∧ Red z m ∧ Shape false b.raw m ∧
      Shape false m a.raw ∧ (¬ H b.raw m) ∧
      ∀ u, Match Eq u b → Sync u.raw b.raw → ∃ s : List (Word × Word),
        (∀ r ∈ s, Seen u a r.1 r.2) ∧
        (∀ r ∈ s, ∀ i ≤ n+1, Forced x y (column n r i) (column n r (i+1))) ∧
        ∀ k : Nat → Nat, 1 ≤ k 2 → ∀ i ≤ n,
          (s.map (fun r => cost k (column n r i))).sum +
          (s.map (fun r => cost k (column n r (i+2)))).sum <
          2 * (s.map (fun r => cost k (column n r (i+1)))).sum := by
  obtain ⟨_,_,_,r,_,d,l,k,w,_,e⟩ :=
    windows (forcedClosed x y) (forcedMatch (approxTrans i j)) p q i j bad n
  refine ⟨_,_,_,r,d,l,k,w,fun u c h => ?_⟩
  obtain ⟨s,v,a,b⟩ := columns e c h
  exact ⟨s,fun _ t => (v _ t).1,a,b⟩

end
#print axioms RangeH.Marks.Clock.TwoEvent.History.Classes.finite
#print axioms RangeH.Marks.Clock.TwoEvent.History.Classes.palette
#print axioms RangeH.Marks.Clock.TwoEvent.History.Classes.fixed
#print axioms RangeH.Marks.Clock.TwoEvent.History.Classes.canonical
#print axioms RangeH.Marks.Clock.TwoEvent.History.Classes.least
#print axioms RangeH.Marks.Clock.TwoEvent.History.Classes.collision
#print axioms RangeH.Marks.Clock.TwoEvent.History.Classes.separate
#print axioms RangeH.Marks.Clock.TwoEvent.History.Classes.shiftClosed
#print axioms RangeH.Marks.Clock.TwoEvent.History.Classes.prediction
#print axioms RangeH.Marks.Clock.TwoEvent.History.Classes.fuelBound
#print axioms RangeH.Marks.Clock.TwoEvent.History.Classes.phases

namespace RangeH.Marks.Clock.TwoEvent.History.Examples
open Classes

-- On I (I I) the nonnegative price and a signed price interchange.
private def price : Bool → Nat → Int
  | false, i => if i = 2 then 1 else 0
  | true, i => if i = 2 ∨ i = 4 ∨ i = 10 then 1 else if i = 6 then -2 else 0

example : Classes.Common price Bool.not ∧ Match (Shift price Bool.not) lo hi ∧
    ∀ u, Shape false lo.raw u → Shape false u hi.raw → H lo.raw u := by
  have g : Classes.Common price Bool.not := by intro i; cases i <;> decide
  have r : Match (Shift price Bool.not) lo hi := by
    unfold lo hi I
    refine .app ?_ (.abs ?_ (.var _ ?_)) (.abs ?_ (.var _ ?_)) <;>
      intro i <;> cases i <;> decide
  have p : Trip [[5]] s lo := .step (.beta (by decide) (.var _ _)
      (.app (.abs (.var _ _)) (.abs (.var _ _)))) (.refl _)
  have q : Trip [[9]] s hi := .step (.app (.abs (.var _ _))
      (.beta (by decide) (.var _ _) (.abs (.var _ _)))) (.refl _)
  have l : Match Eq s s := .app rfl (.abs rfl (.var _ rfl))
    (.app rfl (.abs rfl (.var _ rfl)) (.abs rfl (.var _ rfl)))
  exact ⟨g,r,phases g false (fun j => by simp [price]; split <;> decide)
    (by decide) l q p r .interval⟩

end RangeH.Marks.Clock.TwoEvent.History.Examples

section
open TwoEvent.History TwoEvent.History.Classes

-- The same two-sided ambiguity must recur at actual events.
example {x y t : TwoEvent.History.L} {P Q : List Word} {z}
    (p : Trip P t x) (q : Trip Q t y) (i : Shape false x.raw z)
    (j : Shape false z y.raw) (bad : ¬ H x.raw z) :
    ∃ u, ∀ m, ∃ d e a b rs ps qs h, Match Eq d e ∧ Trip Q d a ∧ Trip P e b ∧
      Match (Forced x y) b a ∧ Tape d rs ∧ Tape e rs ∧ Tape b ps ∧ Tape a qs ∧
      Delete P rs ps ∧ Delete Q rs qs ∧ h ∈ rs ∧ Between (Edge ps qs) Q P h ∧
      (∀ E, Predicts (Forced x y) E → E u h) ∧
      (∀ F, Predicts (fun p q => Forced x y q p) F → F u h) ∧ m ≤ h.count 2 := by
  have a : Match Eq t t := by
    clear p q
    induction t with
    | v => exact .var _ rfl
    | lam _ _ e => exact .abs rfl e
    | ap _ _ _ l r => exact .app rfl l r
  have b : ¬ Aim.interval.agrees t.raw t.raw y.raw x.raw := fun w => bad (w z i j)
  obtain ⟨u,_,f⟩ := collision (forcedClosed x y) a q p (forcedMatch (approxTrans i j)) b
  refine ⟨u,fun m => ?_⟩
  obtain ⟨_,⟨_,_,_,_,_,_,_,_,e,l,r,h,_,_,_,_,_,s,t,g,d,_,a,b,v,k⟩,c,w,n⟩ := f m
  exact ⟨_,_,_,_,_,_,_,_,e,l,r,h,s,t,g,d,a,b,v,k,fun _ => least c,fun _ => least w,n⟩

end
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Layers.path
#print axioms RangeH.Marks.Clock.TwoEvent.Track.count
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Layers.cross
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Layers.up
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Batch.step
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Batch.down
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Layers.down
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Cut.prunes
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Cut.mark
#print axioms RangeH.Marks.Clock.TwoEvent.Track.select
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Cut.transfer
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Layers.copy
#print axioms RangeH.Marks.Clock.TwoEvent.Track.via
#print axioms RangeH.Marks.Clock.TwoEvent.Track.advance
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Point.interval
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Point.next
#print axioms RangeH.Marks.Clock.TwoEvent.Track.within
#print axioms RangeH.Marks.Clock.TwoEvent.Track.assigned
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Layers.supply
#print axioms RangeH.Marks.Clock.TwoEvent.Track.forever
#print axioms RangeH.Marks.Clock.TwoEvent.Track.stream
#print axioms RangeH.Marks.Clock.TwoEvent.Track.original

section
open TwoEvent.Track TwoEvent.Words TwoEvent.Sites

example {f l r : Tm} {ps qs} (c : Closed f)
    (p : Serial (ap f ident) ps l) (q : Serial (ap f (v 0)) qs r) (a : Shape false l r)
    (bad : ¬ H (ap f ident) (ap f bot)) :
    ∃ s : Nat → TwoEvent.Track.Row, (s 0).mid = l ∧ (s 0).top = inst r (lam bot) ∧
      (∃ t u w, raw t = ap f ident ∧ raw u = l ∧ At t [true,false] [[]] ∧
        (∀ j w, At t j w → [] ∈ w → j = [true,false]) ∧
        Trace t u ∧ At u (s 0).path w ∧ [] ∈ w) ∧
      ∀ i, let v := s i
           let w := s (i+1)
           Shape false v.base v.mid ∧ Shape false v.mid v.top ∧
           H v.base (ap f bot) ∧ H v.mid (ap f ident) ∧ H v.top (ap f bot) ∧
           (¬ H v.base v.mid) ∧
           (∃ b o, TwoEvent.Track.Cut v.path v.index v.mid b ∧ Shape false v.base b ∧
             (¬ Sync b v.mid) ∧ TwoEvent.Track.Cut v.path v.index v.top o ∧
             Shape false b o ∧ (¬ Sync o v.top)) ∧
           Layers (fromList true ps) ps.length v.base w.base ∧
           Layers (fromList true ps) ps.length v.mid w.mid ∧
           Layers (fromList true ps) ps.length v.top w.top ∧
           Layers (generated qs) qs.length v.base w.top ∧
           ∃ t u h, raw t = v.mid ∧ raw u = w.mid ∧ At t v.path [[]] ∧
             (∀ j k, At t j k → [] ∈ k → j = v.path) ∧ Trace t u ∧ At u w.path h ∧ [] ∈ h := by
  obtain ⟨s,⟨top,_,e⟩,z,h⟩ := TwoEvent.Track.original c p q a bad
  refine ⟨s,z,top,?_,fun i => ?_⟩
  · rw [← z]
    exact e
  obtain ⟨v,⟨⟨a,b,c,d⟩,k⟩,t,u,w⟩ := h i
  obtain ⟨l,r,n,_⟩ := Point.interval v
  obtain ⟨_,_,_,e,f,g,h,m,s,j⟩ := d
  exact ⟨l,r,t,u,w,n,v.selected,a,b,c,k,_,_,_,e,f,g,h,m.trace,s,j⟩

end
#print axioms RangeH.Marks.Clock.TwoEvent.Track.diagram
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Diagram.dropAt
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Diagram.settle
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Steady.binder
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Steady.application
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Diagram.stabilizes
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Cut.missing
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Cut.live
#print axioms RangeH.Marks.Clock.TwoEvent.Track.away
#print axioms RangeH.Marks.Clock.TwoEvent.Track.increase
#print axioms RangeH.Marks.Clock.TwoEvent.Track.leftDepth
#print axioms RangeH.Marks.Clock.TwoEvent.Track.rightDepth
#print axioms RangeH.Marks.Clock.TwoEvent.Track.provenance
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Batch.raw
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Nested.site
#print axioms RangeH.Marks.Clock.TwoEvent.Track.locate
#print axioms RangeH.Marks.Clock.TwoEvent.Track.passage
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Occurs.mono
#print axioms RangeH.Marks.Clock.TwoEvent.Track.recurrent
#print axioms RangeH.Marks.Clock.TwoEvent.Track.permitted
#print axioms RangeH.Marks.Clock.TwoEvent.Track.needed
#print axioms RangeH.Marks.Clock.TwoEvent.Track.finite
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Bound.prune
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Bound.possible
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Flat.dev
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Flat.path
#print axioms RangeH.Marks.Clock.TwoEvent.Track.continued
#print axioms RangeH.Marks.Clock.TwoEvent.Track.single
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Shallow.down
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Shallow.flat
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Shallow.restrictions
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Shallow.supply
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Shallow.feed
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Shallow.copies
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Shallow.unused
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Shallow.crossing
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Shallow.needs
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Shallow.exposed
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Shallow.refineBoth

section
open TwoEvent.Track TwoEvent.Words TwoEvent.Track.Shallow


example {g h n m} (s : Nat → Row)
    (w : ∀ i, Ready g h n m (s i) ∧ Follows g h n m (s i) (s (i+1))) :
    (∀ d, ∃ a, ∀ i, a ≤ i → d ≤ (s i).path.count true) ∧
    (∀ b, ∃ i, b ≤ i ∧ (s i).path.count true < (s (i+1)).path.count true ∧
      ∃ t u, raw t = (s i).mid ∧ raw u = (s (i+1)).mid ∧
        At t (s i).path [[]] ∧ (∀ j w, At t j w → [] ∈ w → j = (s i).path) ∧
        (Live (raw u) (s (i+1)).path ∧ ∃ w, At u (s (i+1)).path w ∧ [] ∈ w) ∧
        ∃ a b i j, i+1+j = n ∧ Travel g i t a ∧ Nested g [] a b ∧ Travel g j b u) :=
  ⟨away w,recurrent w⟩

example (n : Nat) (a : Tm) (C : Context) {y t u}
    (l : Shape false (C.atTerm (ap (lam (spine n)) a)) y) (q : Red y u)
    (p : Red (C.atTerm (inst (spine n) a)) t) (r : Shape false u t)
    (k : shallow.Path (C.atTerm (inst (spine n) a)) t) :
    Sync (C.atTerm (ap (lam (spine n)) a)) y ∧ Sync u t := by
  have step := (show shallow.Dev (ap (lam (spine n)) a) (inst (spine n) a) from
    .beta (copies n a) (.refl _ _) (.refl _ _)).path
  exact restrictions l ((C.path step).red.trans p) q r (.inl ((C.path step).trans k))

example (forward : Bool) (a b z l r : Tm) (_ : Closed a) (_ : Closed b) (_ : Closed z)
    (_ : Sol (ap D a)) (_ : Sol (ap D b)) (_ : Sol (ap D z))
    (h : if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a))
    (p : Red a l) (q : Red b r) (i : Shape false l z) (j : Shape false z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    ∃ a' b' d l' z' r', Red a a' ∧ Red b b' ∧
      (if forward then a' = lam d ∧ inst d ident = ap D b'
        else b' = lam d ∧ inst d ident = ap D a') ∧
      Red a' l' ∧ Red z z' ∧ Red b' r' ∧ Shape false l' z' ∧ Shape false z' r' ∧
      (¬ H (ap D a') (ap D z')) ∧
      (TwoEvent.Growth.Needs a' l' ∧ TwoEvent.Growth.Needs b' r') ∧
      (∀ ps, Serial a' ps l' → ∃ c ∈ ps, ∃ σ d t p q,
        Red (sub (up σ) c.body) d ∧ Red (sub σ c.arg) t ∧ Sol (ap (lam d) t) ∧
        Live d p ∧ Occurs d p 0 ∧ 2 ≤ p.count true ∧ Live t q ∧ 1 ≤ q.count true) ∧
      (∀ ps, Serial b' ps r' → ∃ c ∈ ps, ∃ σ d t p q,
        Red (sub (up σ) c.body) d ∧ Red (sub σ c.arg) t ∧ Sol (ap (lam d) t) ∧
        Live d p ∧ Occurs d p 0 ∧ 2 ≤ p.count true ∧ Live t q ∧ 1 ≤ q.count true) :=
  Shallow.refineBoth (forward := forward) h p q i j bad

namespace CheckShallow
open Iteration RangeH.Marks.Thunk

private theorem erase (t a : Tm) : shallow.Path (wrap a t) t := by
  have p := (show shallow.Dev (wrap a t) (inst (wk t) a) from
    .beta (unused a t) (.refl _ _) (.refl _ _)).path
  rwa [inst_wk] at p

private theorem padStep (c t) : shallow.Path (pad c t) t := by
  cases c with
  | none => exact .nil _
  | some b =>
    cases b with
    | true =>
      have p := Context.path (Context.abs .hole) (erase (wk t) (v 0))
      exact (p.app (.nil ident)).trans (erase t ident)
    | false => exact ((erase (delay t) ident).app (.nil _)).trans (erase t ident)

private theorem iterI (c n) : shallow.Path (iter c n) ident := by
  induction n with
  | zero => exact .nil _
  | succ n h =>
    have k : shallow.Path (wk (iter c n)) ident := by
      unfold wk; rw [(iterClosed ..).weak _]; exact h
    have j : shallow.Path (ap ident (v 0)) (v 0) :=
      .next (.beta (copies 0 _) (.refl _ _) (.refl _ _)) (.nil _)
    exact Context.path (Context.abs .hole) ((padStep c _).trans ((k.app (.nil _)).trans j))

-- The application can return its argument even when that argument is
-- indispensable. This works at every row and in any enclosing context.
example (C : Context) (c n) (a z t : Tm)
    (p : Red (C.atTerm (ap (iter c n) a)) t)
    (i : Shape false (C.atTerm a) z) (j : Shape false z t) :
    H (C.atTerm a) z := by
  have k : shallow.Path (ap (iter c n) a) a :=
    ((iterI ..).app (.nil _)).trans
      (.next (.beta (copies 0 _) (.refl _ _) (.refl _ _)) (.nil _))
  have d := C.path k
  exact ((restrictions (.refl _ _) p d.red (approxTrans i j) (.inr d)).2.interval i j).eqH

end CheckShallow
end

#print axioms RangeH.Marks.Clock.TwoEvent.Track.Travel.trace
#print axioms RangeH.Marks.Clock.TwoEvent.Words.rawAdd
#print axioms RangeH.Marks.Clock.TwoEvent.Words.rawRename
#print axioms RangeH.Marks.Clock.TwoEvent.Words.rawReplace
#print axioms RangeH.Marks.Clock.TwoEvent.Words.keepPlug
#print axioms RangeH.Marks.Clock.TwoEvent.Words.anyLive
#print axioms RangeH.Marks.Clock.TwoEvent.Words.extra
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.zero
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.closed
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.Dormant.forward
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.Dies.forward
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.Dies.back
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.Dies.down
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.atSame
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.transfer
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.diffuse
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.scale
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.combine
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.multiply
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.Dies.unscale
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.dormantZero
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.zeroStage
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.Stage.more
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.Stage.diff
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.width
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.Lift.on
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.Lift.finite
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.strip.below
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.strip.sync
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.Dies.erase
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.Lift.interval
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.ends
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.paired
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.source
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.clean
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.given
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.Lift.input
#print axioms RangeH.Marks.Clock.TwoEvent.History.Signed.obstruction

section
open TwoEvent.History TwoEvent.History.Signed

example {f l r : Tm} (c : Closed f) (p : Red (ap f ident) l)
    (q : Red (ap f (v 0)) r) (i : Shape false l r) (d : ¬ H (ap f ident) (ap f bot)) :
    ∃ a b, a.raw = inst r (lam bot) ∧ b.raw = l ∧
      Match Eq (Signed.low (name 1 f)) (Signed.high (name 1 f)) ∧
      (∃ P Q, Trip P (Signed.low (name 1 f)) a ∧ Trip Q (Signed.high (name 1 f)) b) ∧
      Shape false b.raw a.raw ∧
      ∀ A : List Nat, ∀ v : Nat → Rate, v 0 = unitRate 4 →
        (∀ j, j ≤ A.length → ∀ d, d ∉ A → v j d = 0) →
        ¬ (Match (AtRate Signed.nil (v 0)) b a ∧
          ∀ j, j < A.length → Match (AtRate (v j) (v (j+1))) b a) := by
  obtain ⟨a,b,w,t,k,h⟩ := Signed.obstruction c p q i d
  exact ⟨a,b,w,t,k.direct,k.ways,k.reverse,h⟩

end

namespace RangeH.Marks.Clock.TwoEvent.History.Signed.Checks
open Frontier

private def I (n : Nat) := L.lam unit (.v (base [n]) 0)
private def token := L.lam unit (name 1 bot)
private def out := tick false unit
private def ins := tick true unit

-- F u = (λa.(λb.I) u) I, with separate names on the two I bodies.
private def plain := L.lam unit
  (.ap unit (.lam unit (.ap unit (.lam unit (I 5)) (.v unit 1))) (I 6))
private def left := fire out unit (.ap unit (.lam unit (I 5)) (rise ins (I 4))) (I 6)
private def right := L.ap out (.lam unit (fire unit unit (I 5) (rise ins token))) (I 6)

private theorem r0 : Return (low plain) (high plain) right left := by
  refine ⟨paired _,⟨[[]],[[]],?_,?_⟩,.refl _ _⟩
  · refine .step (.beta (by decide) (.refl _ _) (.refl _ _)) ?_
    exact .step (.app (.abs (.beta (by decide) (.refl _ _) (.refl _ _))) (.refl _ _))
      (.refl _)
  refine .step (.beta (by decide) (.refl _ _) (.refl _ _)) ?_
  exact .step (.beta (by decide) (.refl _ _) (.refl _ _)) (.refl _)

private def price : Nat → Rate
  | 0 => unitRate 4
  | 1 => unitRate 6
  | _ => Signed.nil

example : H (.ap plain.raw ident) (.ap plain.raw bot) := by
  have m : Lift left right price 2 := by
    have h (f g : Rate) (j : f 5 = g 5) (k : f 4 = g 6) : Match (AtRate f g) left right := by
      refine .app ?_ (.abs ?_ (.abs ?_ (.var _ ?_))) (.abs ?_ (.var _ ?_))
      all_goals simp [AtRate,amount,base,unit,out,ins,tick,cat] <;> assumption
    refine ⟨h _ _ rfl rfl,fun i e => ?_⟩
    have d : i = 0 ∨ i = 1 := by omega
    rcases d with rfl|rfl <;> exact h _ _ rfl rfl
  refine m.input r0 (by rfl) [4,6] (by decide) ?_ rfl
  intro i e j k
  have d : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  simp at k
  rcases d with rfl|rfl|rfl <;> simp [price,unitRate,Signed.nil,k]

-- F u = (λg.(λa.(λb.g) u) g) I. The name on the bound
-- variable of the final I is now the same on both copies.
private def shared := L.lam unit
  (.ap unit (.lam unit (.ap unit (.lam unit
    (.ap unit (.lam unit (.v (base [7]) 2)) (.v (base [8]) 2))) (.v (base [9]) 0))) (I 5))
private def first := rise (base [7]) (rise ins (I 5))
private def last := rise (base [9]) (rise ins (I 5))
private def one := fire (cat out out) unit
  (.ap unit (.lam unit first) (rise (base [8]) (rise ins (I 4)))) last
private def two := L.ap (cat out out) (.lam unit
  (fire unit unit first (rise (base [8]) (rise ins token)))) last

private theorem r1 : Return (low shared) (high shared) two one := by
  refine ⟨paired _,⟨[[]],[[]],?_,?_⟩,.refl _ _⟩
  · refine .step (.beta (by decide) (.refl _ _) (.refl _ _)) ?_
    refine .step (.beta (by decide) (.refl _ _) (.refl _ _)) ?_
    exact .step (.app (.abs (.beta (by decide) (.refl _ _) (.refl _ _))) (.refl _ _))
      (.refl _)
  refine .step (.beta (by decide) (.refl _ _) (.refl _ _)) ?_
  refine .step (.beta (by decide) (.refl _ _) (.refl _ _)) ?_
  exact .step (.beta (by decide) (.refl _ _) (.refl _ _)) (.refl _)

example : Return (low shared) (high shared) two one ∧ one.raw = two.raw ∧
    (∀ g, ¬ Match (AtRate (unitRate 4) g) one two) ∧
    H (.ap shared.raw ident) (.ap shared.raw bot) := by
  obtain ⟨_,_,p,q⟩ := r1.ways
  refine ⟨r1,rfl,?_,q.raw.eqH.trans ((show H one.raw two.raw from .refl _).trans ?_)⟩
  · intro g h
    have l : Sol one.raw := sol_ident.back (show Red (.ap (.lam ident) ident) ident from
      (show Red (.ap (.lam ident) ident) (inst ident ident) from .beta _ _))
    unfold one two fire plug fill rise first last I at h
    cases h with
    | erase d => exact d l
    | app _ s t =>
      cases s with
      | erase d => exact d l.left
      | abs _ s =>
        cases s with
        | erase d => exact d sol_ident
        | abs _ s =>
          cases s with
          | erase d => exact d (.var _ _)
          | var _ v =>
            cases t with
            | erase d => exact d sol_ident
            | abs _ t =>
              cases t with
              | erase d => exact d (.var _ _)
              | var _ w =>
                simp [AtRate,amount,unitRate,base,cat,unit] at v w
                omega
  apply p.raw.eqH.symm.trans
  change H (.ap shared.raw (.lam (name 1 bot).raw)) _
  rw [name.raw]
  exact .app (.refl _) absBot

end RangeH.Marks.Clock.TwoEvent.History.Signed.Checks
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Atom.lower
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Move.eq
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Move.dead
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Move.down
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Move.squeeze
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.fixed
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.single
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.insert
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Atom.weaken
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Atom.plain
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Atom.var
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Atom.ident
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.separate
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.expand
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.crossing
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.diagonalMoves
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.slices
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Chain.top
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Chain.move
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Chain.bound
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.peak
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.around
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.split
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.irreversibility
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Jump.conflict
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.first
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.onset
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.forward
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.backward
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.both
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Has.move
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Has.under
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Has.above
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Has.read
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.most
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.Gain.conflict
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.ordered
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.commonThreshold
#print axioms RangeH.Marks.Clock.TwoEvent.Absorb.cut

section
open TwoEvent.Absorb
example (s d : Env) (a m b : Tm)
    (e : ∀ i, H (s i) (sub s (d i))) (h : Red (sub d b) a)
    (l : Shape false a m) (r : Shape false m b) : H (sub s b) (sub s m) :=
  fixed e (.red h) l r
example (u d t x b : Tm) (k : H u (inst d u)) (l : Shape false d t) (r : Shape false t x)
    (h : Red (sub (push x (fun i => v (i+1))) b) b) :
    H (inst b u) (inst b (inst t u)) := TwoEvent.Absorb.insert k l r h
example (a b z l r : Tm) (_ : Closed a) (_ : Closed b) (_ : Closed z)
    (s : Sol (ap D a)) (_ : Sol (ap D b)) (_ : Sol (ap D z))
    (m : Turns 2 (ap D a) (ap D b)) (p : Red a l) (q : Red b r)
    (i : Shape false l z) (j : Shape false z r) (bad : ¬ H (ap D a) (ap D z)) :
    ∃ w₀ w x y u n, (w₀ = ident ∨ w₀ = Tm.v 0) ∧ Red a (lam (inst w w₀)) ∧
      Red b (lam (TwoEvent.right w)) ∧ Red (inst w w₀) x ∧ Red z (lam u) ∧
      Red (TwoEvent.right w) y ∧ Shape false x u ∧ Shape false u y ∧
      Chain (ap D a) (ap D z) supply n x ∧
      ∀ ps, Serial (TwoEvent.right w) ps y → ∃ c ∈ ps,
        (¬ Chain (ap D a) (ap D z) supply (n+1) c.start) ∧
        Chain (ap D a) (ap D z) supply (n+1) c.finish ∧
        2 ≤ uses 0 c.body ∧ ∃ t, Shape false t c.arg ∧ Sol (sub (localAt c.ctx supply) t) ∧
        ¬ H (sub (localAt c.ctx supply) t) (sub (localAt c.ctx supply) c.arg) := by
  obtain ⟨_,_,_,_,_,e,f,g,t,k,h,l,r,n,v,_,w⟩ := forward s m p q i j bad
  refine ⟨_,_,_,_,_,n,e,f,g,t,k,h,l,r,v,?_⟩
  intro ps a
  obtain ⟨_,e,d⟩ := w ps a
  exact ⟨_,e,d.1,d.2,d.conflict.1,d.conflict.2.1⟩
example (f l r : Tm) (c : Closed f) (p : Red (ap f ident) l) (q : Red (ap f (v 0)) r)
    (i : Shape false l r) (d : ¬ H (ap f ident) (ap f bot)) :
    let a := ap f bot
    let b := ap f ident
    ∃ n, (∃ u, Shape false u l ∧ Chain a b supply n u) ∧
      (¬ Has a b supply (n+1) l) ∧ (¬ Has a b supply (n+1) (ap f (v 0))) ∧
      Has a b zero (n+1) r ∧ ∀ ps, Serial (ap f (v 0)) ps r →
        (∃ c ∈ ps, Gain a b supply (n+1) c ∧ Gain a b zero (n+1) c) ∨
        ∃ i c j d k, ps = i ++ (c :: (j ++ (d :: k))) ∧
          Gain a b supply (n+1) c ∧ Gain a b zero (n+1) d :=
  commonThreshold c p q i d

namespace CheckSupply
open RangeH.Code
private def pair := lam (ap (v 0) (ap (v 1) (v 1)))
private def body (x) := ap (lam pair) (ap (v 0) x)
private def F (x) := lam (body x)
private theorem test {x : Tm} (c : Closed x) (e : Red x delta) :
    H (ap (F x) ident) (ap (F x) bot) ∧ ¬ Indivisible (ap (v 0) x) := by
  have k : Closed (F x) := by
    exact ⟨by simp [Bdd,pair],Nat.zero_lt_succ _,embed c 1⟩
  have f (t : Tm) : Red (ap (F x) t) (ap (lam pair) (ap t x)) := by
    have h := Red.beta (body x) t
    change Red _ (ap (lam pair) (ap t (sub (push t v) x))) at h
    rw [c.fixed] at h
    exact h
  have d : Red (ap ident x) delta := (Red.beta (v 0) x).trans e
  have g : Red (ap (wk (ap ident x)) (wk (ap ident x))) bot :=
    (d.mapRen Nat.succ).ap (d.mapRen Nat.succ)
  have j : Shape false (inst pair (ap ident x)) (inst pair (ap (v 0) x)) :=
    .abs (.app (.var _) (.erase (fun h => not_sol_bot (h.fwd g)) (by simp)))
  have l : Move supply (ap (lam pair) (ap (v 0) x)) supply (ap (F x) (v 0)) := by
    have m := expand (Atom.var supply 0) (body x)
    change Move _ (ap (lam pair) (ap (v 0) (sub (push (v 0) v) x))) _ _ at m
    rw [c.fixed] at m
    exact m
  have a : Atom zero (ap (v 0) x) := by
    intro t h s
    have u := (h.mapSub (s := zero) (r := zero) (fun _ => .refl _ _)).sol s
    exact (not_sol_bot u.left).elim
  refine ⟨cut k ((f ident).trans (.beta _ _)) ((f (v 0)).trans (.beta _ _)) j l
    (expand a _),?_⟩
  intro z
  have h := (z _ (.app (.var _) (blank _)) (.app (.var _ _))).uniform supply
  rw [sub,sub,co.fixed,sub,c.fixed] at h
  have ds : Sol delta := .under (.app (.var _ _))
  exact not_sol_bot ((h.symm.sol (ds.back d)).fwd (Red.beta (v 0) bot))
example (c n) :
    let x := ap (lam delta) (Iteration.call c n)
    H (ap (F x) ident) (ap (F x) bot) ∧ ¬ Indivisible (ap (v 0) x) :=
  test ⟨by simp [Bdd,delta],Iteration.callClosed c n⟩ (.beta _ _)
end CheckSupply
end
#print axioms RangeH.Marks.Clock.TwoEvent.Track.toggle
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Focus.strict
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Focus.keep
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Focus.live
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Cut.restrict
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Focus.sharpen
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Refines.step
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Through.event
#print axioms RangeH.Marks.Clock.TwoEvent.Track.findFocus
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Refines.shape
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Refines.enlarge
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Sharp.localChange
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Sharp.localNecessary
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Sharp.each
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Witness.next
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Witness.distinct
#print axioms RangeH.Marks.Clock.TwoEvent.Track.Witness.forever
#print axioms RangeH.Marks.Clock.TwoEvent.Track.BandRun.away
#print axioms RangeH.Marks.Clock.TwoEvent.Track.BandRun.late
#print axioms RangeH.Marks.Clock.TwoEvent.Track.switches

section
open TwoEvent.Track TwoEvent.Words TwoEvent.Sites

example {f l r : Tm} {ps qs} (c : Closed f)
    (p : Serial (ap f ident) ps l) (q : Serial (ap f (v 0)) qs r) (a : Shape false l r)
    (bad : ¬ H (ap f ident) (ap f bot)) :
    ∃ u : Nat → TwoEvent.Track.Stage, (u 0).mid = l ∧ (u 0).top = inst r (lam bot) ∧
      Through (fromList true ps) ps.length (TwoEvent.Track.initial f) (u 0).out ∧
      (∀ d, ∃ t, ∀ i, t ≤ i →
        d ≤ (u i).out.pos.count true ∧ d ≤ (u i).back.pos.count true) ∧
      ∀ i, let s := u i
           let t := u (i+1)
           let b := ap f bot
           H s.low b ∧ H s.mid (ap f ident) ∧ H s.top b ∧
           Shape false s.low s.out.low ∧
           TwoEvent.Track.Cut s.out.pos s.out.ix s.out.high s.out.low ∧
           Shape false s.out.high s.mid ∧ Shape false s.mid s.back.low ∧
           TwoEvent.Track.Cut s.back.pos s.back.ix s.back.high s.back.low ∧
           Shape false s.back.high s.top ∧ s.out.pos ≠ s.back.pos ∧
           H b s.out.low ∧ ¬ H b s.out.high ∧ ¬ H b s.back.low ∧ H b s.back.high ∧
           (∀ z, Shape false s.out.low z → Shape false z s.out.high →
             ¬ Shape true z s.out.high → H b z) ∧
           (∀ z, Shape false s.back.low z → Shape false z s.back.high →
             ¬ Shape true z s.back.high → ¬ H b z) ∧
           Layers (fromList true ps) ps.length s.low t.low ∧
           Layers (fromList true ps) ps.length s.mid t.mid ∧
           Layers (fromList true ps) ps.length s.top t.top ∧
           Layers (generated qs) qs.length s.low t.top ∧
           Through (fromList true ps) ps.length s.out t.out ∧
           Through (fromList true ps) ps.length s.back t.back := by
  obtain ⟨u,j,k,b,d,h⟩ := switches (c := singleColour (ap f bot)) c p q a (.refl _)
    (fun e => bad (H.symm e))
  refine ⟨u,j,k,b,d.away,fun i => ?_⟩
  obtain ⟨m,n,w⟩ := h i
  obtain ⟨v,s⟩ := d i
  have x : H (ap f bot) (u i).back.high := Classical.byContradiction v.right.2.1.last
  exact ⟨m,n,w,v.left.1,v.left.2.1.cut,v.left.2.2,v.right.1,v.right.2.1.cut,v.right.2.2,
    v.distinct,v.left.2.1.first,v.left.2.1.last,v.right.2.1.first,x,
    fun _ i j k => v.sharp i j k,fun _ i j k => v.also i j k,s.lower,s.middle,s.upper,s.diagonal,s.left,s.right⟩

namespace CheckRegister
open RangeH.Code RangeH.Guard

private def grow (x : Tm) : Nat → Tm
  | 0 => Register.hide x
  | n+1 => lam (ap (v 0) (grow x n))

private theorem step {x} (cl : Closed x) (n) : Red (grow x n) (grow x (n+1)) := by
  induction n with
  | zero =>
    have h := (Register.unfold x).trans
      ((Red.apR ((Register.start x).mapRen Nat.succ) (c := v 0)).lam)
    change Red _ (lam (ap (v 0) (ren _ (Register.hide x)))) at h
    rw [(Register.hideClosed cl).weak] at h
    exact h
  | succ n ih => exact ih.apR.lam

private theorem path {x} (cl : Closed x) (n) : Red (Register.hide x) (grow x n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact ih.trans (step cl n)

private theorem under {x y} (h : Approx x y) (n) : Approx (grow x n) (grow y n) := by
  induction n with
  | zero => exact Register.shape.mpr h
  | succ n ih => exact .abs (.app (.var _) ih)

private theorem deep {x y} (_h : Approx x y) (n) (p) (l : Live (grow y n) p)
    (e : ¬ Live (grow x n) p) : n ≤ p.count true := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    cases l with
    | under l =>
      cases l with
      | left _ v =>
        cases v
        exact (e (.under (.left (.app (.var _ _)) (.here _)))).elim
      | right _ v =>
        have t := ih _ v (fun w => e (.under (.right (.app (.var _ _)) w)))
        simpa using Nat.succ_le_succ t

private def X := box bot bot
private def Y := box ident bot
private def Z := box ident ident
private def C := (singleColour (Register.hide Y)).other

-- Both signs of the same class test at growing depths without a return path.
example (n : Nat) :
    (∃ s t, Refines C (grow X n) (grow Y n) s ∧ Sharp C s.low s.high ∧
      Refines C.other (grow Y n) (grow Z n) t ∧ Sharp C.other t.low t.high ∧
      n ≤ s.pos.count true ∧ n ≤ t.pos.count true) ∧
      ¬ Below (grow Z n) (grow X n) := by
  have cl : Closed X := boxBdd co co
  have cm : Closed Y := boxBdd ci co
  have cr : Closed Z := boxBdd ci ci
  have a : Approx X Y := boxApprox (blank _) (.refl _ _)
  have b : Approx Y Z := boxApprox (.refl _ _) (blank _)
  have i : C.on (grow X n) := by
    intro h
    have e : H Y X := Register.equal.mp (H.trans h (path cl n).eqH.symm)
    exact H.neBot (((projL ident bot).eqH.symm.trans (H.app e (.refl _))).trans
      (projL bot bot).eqH)
  have j : ¬ C.on (grow Y n) := fun h => h (path cm n).eqH
  have k : C.on (grow Z n) := by
    intro h
    have e : H Y Z := Register.equal.mp (H.trans h (path cr n).eqH.symm)
    exact H.neBot (((projR ident ident).eqH.symm.trans (H.app e.symm (.refl _))).trans
      (projR ident bot).eqH)
  obtain ⟨s,f,v⟩ := findFocus (c := C) (under a n) i j
  obtain ⟨t,g,w⟩ := findFocus (c := C.other) (under b n) j (fun h => h k)
  refine ⟨⟨_,_,f,v,g,w,deep a n _ (f.2.1.live.mono f.2.2)
    (fun l => f.2.1.cut.missing (l.mono f.1)),deep b n _ (g.2.1.live.mono g.2.2)
    (fun l => g.2.1.cut.missing (l.mono g.1))⟩,?_⟩
  intro bad
  have e : Below Z X := Register.order.mp
    ((Below.eq (path cr n).eqH).trans (bad.trans (.eq (path cl n).eqH.symm)))
  obtain ⟨_,_,p,q,l⟩ := e.project.1.directed
  exact not_sol_bot ((l.sol (sol_ident.fwd p)).back q)
end CheckRegister
end
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.trace
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.pairAt
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Walk.snoc
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Walk.rev
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Walk.ordered
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.surround
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Record.map
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.route
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.lengths
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.displaced
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.ordered
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.richName
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Rich.red
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Limit.mono
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.finite
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.ratioClosed
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.controlled
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.levels.high
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.climb
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.pairSize
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.mountains
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.bounds
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.peaks
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.fork
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.original
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.stairs
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Mountain.both
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.necessary
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.enlargeVisit
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.monotone
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Direct.rename
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Direct.supply
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Direct.reduce
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.measured
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.directRise
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.staysDirect
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.direct
#print axioms RangeH.Marks.Clock.TwoEvent.History.Start.visit
#print axioms RangeH.Marks.Clock.TwoEvent.History.descent

section
open TwoEvent.History TwoEvent.History.Index

example (a b z l r : Tm) (_ : Closed a) (_ : Closed b) (_ : Closed z)
    (_ : Sol (ap D a)) (_ : Sol (ap D b)) (_ : Sol (ap D z))
    (m : Turns 2 (ap D a) (ap D b)) (p : Red a l) (q : Red b r)
    (i : Shape false l z) (j : Shape false z r) (bad : ¬ H (ap D a) (ap D z)) :
    ∃ P Q x y K N, Trip P (name 0 (ap D a)) x ∧ Trip Q (name 0 (ap D a)) y ∧
      x.raw = ap D r ∧ y.raw = ap D l ∧ 2 ≤ K ∧
      (∀ w ∈ P, w.length < N) ∧ (∀ w ∈ Q, w.length < N) ∧
      ∀ d, N ≤ d → ∀ k, Find .interval (Ratio K) P Q (Mountain P Q K d k)
        (levels d K k) (name 0 (ap D a)) (ap D a) (ap D a) (ap D r) (ap D l) :=
  TwoEvent.History.Index.original (forward := true) m p q i j bad

example (x : TwoEvent.History.L) (v : Rich x) (y : Tm)
    (l : Below x.raw y) (r : Below y x.raw) (d : ¬ H x.raw y) (k : Nat) :
    ∃ m t rs, Visit m x t ∧ Sol t.raw ∧ Tape t rs ∧
      ∃ i j h, j < rs.length ∧ h < rs.length ∧ Stairs rs true k i j ∧ Stairs rs false k h j :=
  necessary ⟨_,l,r,d⟩ v k

example (f : Tm) (s : Direct f) (h : Below (ap f ident) (ap f bot)) :
    H (ap f ident) (ap f bot) := by
  have k : Direct (ap f bot) := ⟨s,by simp [Direct,bot,delta,returns,headZero]⟩
  apply Classical.byContradiction
  exact fun d => direct k ⟨_,.app (.refl _) (Directed.below ⟨_,_,.refl _,.refl _,blank _⟩),h,fun e => d e.symm⟩

namespace CheckDirect
private def stack : Nat → Tm
  | 0 => lam (lam (ap (v 0) (v 1)))
  | n+1 => lam (ap (v 0) (stack n))

private def gen :=
  lam (lam (lam (ap (ap (v 0) (ap (v 1) (v 1)))
    (ap (ap (v 2) (v 2)) (lam (ap (v 0) (v 2)))))))

private def call (n) := ap (ap gen gen) (stack n)
private def row (n) := ap (stack n) (stack n)
private theorem closed (n) : Closed (stack n) := by
  induction n with
  | zero => simp [stack,Closed,Bdd]
  | succ n i => exact ⟨Nat.zero_lt_succ _,Code.embed i 1⟩

private theorem step (n) :
    Turn (call n) (lam (ap (ap (v 0) (row n)) (call (n+1)))) := by
  let body := lam (ap (ap (v 0) (ap (v 1) (v 1)))
    (ap (ap gen gen) (lam (ap (v 0) (v 2)))))
  have a : Turn (ap gen gen) (lam body) := .beta _ _
  have b := Turn.beta body (stack n)
  have e : wk (stack n) = stack n := (closed n).weak Nat.succ
  change Turn _ (lam (ap (ap (v 0) (ap (wk (stack n)) (wk (stack n))))
    (ap (ap gen gen) (lam (ap (v 0) (wk (wk (stack n)))))))) at b
  rw [e,e] at b
  exact .more a b

private theorem peel (n t) : Turn (ap (stack (n+1)) t) (ap t (stack n)) := by
  have h := Turn.beta (ap (v 0) (stack n)) t
  change Turn _ (ap t (sub (push t Tm.v) (stack n))) at h
  rw [(closed n).fixed] at h
  exact h

private theorem steps (n) :
    Turns (2*n+1) (row n) (lam (ap (v 0) (stack 0))) := by
  induction n with
  | zero => exact .next (.beta _ _) (.nil _)
  | succ n i =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega]
    exact .next (peel n _) (.next (peel n _) i)

example : Closed (call 0) ∧ (¬ Tied (call 0)) ∧
    ∀ n, Inside (call 0) (row n) ∧ Sol (row n) ∧
      Complete (2*n+1) (row n) (lam (ap (v 0) (stack 0))) := by
  have t : Direct (call 0) := by simp [call,stack,gen,Direct,returns,headZero]
  refine ⟨by simp [Closed,call,stack,gen,Bdd],direct t,fun n => ?_⟩
  have r (k) : Inside (call 0) (call k) := by
    induction k with
    | zero => exact .refl _
    | succ k i => exact (i.next (step k)).under.right
  exact ⟨((r n).next (step n)).under.left.right,
    Sol.back (.under (.app (.var _ _))) (steps n).red,steps n,by intro v h; cases h⟩
end CheckDirect
end
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.Simple.nodup
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.reverse
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.exit
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.Reach.widen
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.Exit.widen
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.Conflict.widen
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.conflict
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.necessary
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.mark.typed
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.mark.raw
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.mark.same
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.Typed.rich
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.tagAppend
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.Typed.plugged
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.Typed.red
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.linkClosed
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.linked
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.both
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.sublists
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.one
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.slots_mark
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.start
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.tallyLam
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.tallyApp
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.fireBound
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.serial
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.Thin.independent
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.Thin.right
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.interval
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.earlier

section
open TwoEvent.History TwoEvent.History.Index.Origin

example (forward : Bool) (a b z l r : Tm) (_ : Closed a) (_ : Closed b) (_ : Closed z)
    (_ : Sol (ap D a)) (_ : Sol (ap D b)) (_ : Sol (ap D z))
    (h : if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a))
    (p : Red a l) (q : Red b r) (i : Shape false l z) (j : Shape false z r)
    (bad : ¬ H (ap D a) (ap D z))
    (ps : List Contraction) (v : if forward then Serial a ps l else Serial b ps r) :
    ∃ d ∈ ps, 2 ≤ uses 0 d.body ∧ 0 < arity d.arg := by
  apply Classical.byContradiction
  intro e
  have k : Cheap ps := by
    intro d w
    unfold TwoEvent.History.Index.Origin.Light
    have t : ¬ (2 ≤ uses 0 d.body ∧ 0 < arity d.arg) := fun z => e ⟨_,w,z⟩
    omega
  apply bad
  exact earlier (forward := forward) h p q i j (by cases forward <;> exact ⟨ps,v,k⟩)

example (x a b : TwoEvent.History.L) (P Q : List Word) (l : Match Eq x x)
    (v : Typed x) (p : Trip P x a) (q : Trip Q x b)
    (z : Tm) (i : Shape false b.raw z) (j : Shape false z a.raw) (bad : ¬ H b.raw z)
    (n : Nat) :
    let E := graph (reserved ++ links b a)
    ∃ h, n ≤ h.count 2 ∧ ∃ s ∈ P, ∃ t ∈ Q,
      Exit (TwoEvent.History.Index.Origin.flip E) (tag h) (tag s) ∧ Exit E (tag h) (tag t) :=
  both (c := .interval) l p q (approxTrans i j) v v (fun a => bad (a z i j)) n

private def tree : Nat → Tm
  | 0 => v 0
  | n+1 => ap (tree n) (tree n)

example (n : Nat) (t z : Tm)
    (p : Red (lam (ap (lam (tree (n+1))) (tree n))) t)
    (i : Shape false (lam (inst (tree (n+1)) (tree n))) z) (j : Shape false z t) :
    H (lam (ap (lam (tree (n+1))) (tree n))) z := by
  have h : arity (tree n) = 0 := by clear p i; induction n <;> simp_all [tree,arity]
  have w : Thin (lam (ap (lam (tree (n+1))) (tree n))) (lam (inst (tree (n+1)) (tree n))) := by
    refine ⟨_,.cons ⟨.abs .hole,_,_⟩ (.nil _),?_⟩
    intro c u
    obtain rfl := List.mem_singleton.mp u
    exact .inr h
  exact TwoEvent.History.Index.Origin.interval (Red.beta _ _).lam p i j (.inl w)
end
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.Blanks.shift
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.unmarked
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.under
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.openArm
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.inputs
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.twoLists
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.independentRight
section
open TwoEvent.History.Index.Origin

example (d a b l r : Tm) (ps : List Contraction) (lo : ¬ Sol a)
    (p : Red (inst d b) l) (q : Serial d ps r) (j : Shape false l (inst r a))
    (w : ∀ c ∈ ps, uses 0 c.body ≤ 1 ∨ arity c.arg = 0) : H (inst d a) (inst d b) :=
  openArm lo p ⟨_,q,w⟩ j

example (f l r : Tm) (c : Closed f) (ps qs : List Contraction)
    (p : Serial (ap f ident) ps l) (q : Serial (ap f (v 0)) qs r)
    (h : Shape false l r) (bad : ¬ H (ap f ident) (ap f bot)) :
    (∃ d ∈ ps, 2 ≤ uses 0 d.body ∧ 0 < arity d.arg) ∧
    (∃ d ∈ qs, 2 ≤ uses 0 d.body ∧ 0 < arity d.arg) :=
  twoLists c p q h bad

namespace CheckOpenArm
def funBody (g : Tm) := ap (lam g) (ap (ap (v 0) (v 0)) bot)
def after (g a : Tm) := ap (lam g) (ap (ap a a) bot)
private theorem run {g} (c : Closed g) (a) :
    inst (funBody g) a = after g a := by
  unfold inst funBody after
  simp only [sub,c.fixed,co.fixed]
  rfl

example (c : Option Bool) (n : Nat) :
    let g := lam (ap (v 0) (Iteration.call c n))
    let f := lam (funBody g)
    let l := after g ident
    let r := after g (v 0)
    Red (ap f ident) l ∧ Red (ap f (v 0)) r ∧ Approx l r ∧ ¬ Twin l r ∧
      H (ap f ident) (ap f bot) := by
  intro g f l r
  have k : Closed g := ⟨Nat.zero_lt_succ _,RangeH.Code.embed (Iteration.callClosed c n) _⟩
  have p : Red (ap f ident) l := by unfold l; rw [← run k]; exact .beta _ _
  have q : Serial (ap f (v 0)) [⟨.hole,funBody g,v 0⟩] r := by
    unfold r
    rw [← run k]
    exact .cons ⟨.hole,funBody g,v 0⟩ (.nil _)
  have dead : ¬ Sol (ap (ap ident ident) bot) := by
    have h : Red (ap (ap ident ident) bot) bot :=
      (Red.beta (v 0) ident).apL.trans (.beta _ _)
    exact fun d => not_sol_bot (d.fwd h)
  have i : Approx l r := .app (.refl _ _) (.erase dead (by simp))
  have t : Thin (ap f (v 0)) r := by
    refine ⟨_,q,?_⟩
    intro d e
    obtain rfl := List.mem_singleton.mp e
    exact .inr rfl
  refine ⟨p,q.red,i,?_,inputs (by
    change Bdd 1 (funBody g)
    exact ⟨RangeH.Code.embed k _,⟨⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩,RangeH.Code.embed co _⟩⟩)
    ci p q.red i (.inr t)⟩
  intro e
  have live : Sol (ap (ap (v 0) (v 0)) bot) := .app (.app (.var _ _))
  have x : Sol l := by
    have u := Red.beta g (ap (ap ident ident) bot)
    unfold inst at u
    rw [k.fixed] at u
    exact (show Sol g from .under (.app (.var _ _))).back u
  unfold l r after at e
  cases e with
  | erase u => exact u x
  | app _ x => exact dead ((Twin.flip x).sol live)
end CheckOpenArm
end
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.paired
#print axioms RangeH.Marks.Clock.TwoEvent.History.Index.Origin.everyJoin

section
open TwoEvent.History.Index.Origin TwoEvent.Absorb

example (a b l r : Tm) (e : Shape false a b) (p : Red a l) (q : Red b r)
    (i : Shape false r l) (ps : List Contraction)
    (v : Serial a ps l ∨ Serial b ps r)
    (d : ∀ c ∈ ps, uses 0 c.body ≤ 1 ∨ arity c.arg = 0) :
    Sync a b ∧ Sync r l :=
  TwoEvent.History.Index.Origin.paired e p q i (v.elim (fun s => .inl ⟨_,s,d⟩) (fun s => .inr ⟨_,s,d⟩))

example (f l r : Tm) (c : Closed f) (p : Red (ap f ident) l)
    (q : Red (ap f (v 0)) r) (i : Shape false l r) (d : ¬ H (ap f ident) (ap f bot)) :
    let a := ap f bot
    let b := ap f ident
    ∃ n, Has a b TwoEvent.Absorb.supply n l ∧ (¬ Has a b TwoEvent.Absorb.supply (n+1) l) ∧
      (∀ vs, Serial (ap f (v 0)) vs r → Ordered a b (n+1) vs) ∧
      ∀ j ps qs, Serial l ps j → Serial (inst r ident) qs j →
        (∃ x ∈ ps, 2 ≤ uses 0 x.body ∧ 0 < arity x.arg) ∧
        (∃ x ∈ qs, 2 ≤ uses 0 x.body ∧ 0 < arity x.arg) ∧
        ∃ y ∈ ps, (¬ Has a b Tm.v (n+1) y.start) ∧ Has a b Tm.v (n+1) y.finish ∧
          2 ≤ uses 0 y.body ∧ Split (localAt y.ctx Tm.v) y.arg ∧
          Split (localAt y.ctx Tm.v) (inst y.body y.arg) ∧ Split Tm.v y.finish := by
  intro a b
  obtain ⟨n,m,k,h,w⟩ := everyJoin c p q i d
  refine ⟨_,m,k,h,?_⟩
  intro j ps qs x y
  obtain ⟨u,v,t,g,s⟩ := w j ps qs x y
  obtain ⟨o,e,l,r,_⟩ := s.conflict
  exact ⟨u,v,t,g,s.1,s.2,o,e,l,r⟩

end
