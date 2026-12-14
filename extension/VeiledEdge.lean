import extension.VeiledDelayed
import extension.VeiledCommon

/- If the next argument computes the original input, a failure
   with no descent must already be visible on the operators. -/
namespace RangeH.Marks.Clock
open L Frontier

def Deeper (k l : Nat) (s t : Nat → Tm) :=
  (∀ i, i ≤ k → Inner (s i) ∧ Inner (t i)) ∧
    ∃ d z w, 0 < d ∧ RowFrom l (k-l) d s z ∧ RowFrom l (k-l) d t w ∧
      (∀ i, i ≤ k-l → Approx (z i) (w i) ∧ Parts (z i) (w i)) ∧
      ∀ i, i < k-l → Parts (w i) (z (i+1))

def PureTest (c : Aim) (k l : Nat) (p : Nat → Nat) (s t : Nat → Tm) :=
  ∀ i j, i < k → (i = l ∧ j = i+1 ∨ i+1 = l ∧ j = i) → p l < p j →
    (Sends (p j - p l) (s l) →
      ¬ StableEdge c (operatorOf (s i)) (operatorOf (s (i+1))) (operatorOf (s l)) (operatorOf (t l))) ∧
    ((i = l ∧ PureSend (p j-p l) (s l) ∨ i+1 = l ∧ PureSend (p j-p l) (t l)) → Deeper k l s t)

namespace Events
variable {x y a b t : L} {k d n m l : Nat} {rs ps qs : List Rank} {c : Aim} {C : Tm → Tm}
  {w f g : Nat → Nat} {U V : Tm}

theorem veiledEdge {σ τ : MapL} (h : Link Eq x y) (s : Sol x.raw)
    (p : Red x.raw a.raw) (q : Red y.raw b.raw) (r : Link (Spread d) b a)
    (u : Run x rs) (v : Run b ps) (e : Run a qs) (len : ps.length = qs.length)
    (vs : Veil σ) (vt : Veil τ) (ra : Rooted a.raw) (rb : Rooted b.raw)
    (aChart : Chart n rs.length ps.length x (fill σ a) f) (z : Chart n rs.length ps.length y (fill τ b) g)
    (chain : Chain g f ps.length k w)
    (seq : Sequence k x.raw y.raw w (fun i => (state x (w i)).raw)
      (fun i => (state y (w i)).raw))
    (dC : Slot C) (bad : ¬ Focus c C x.raw y.raw a.raw b.raw)
    (reach : LastAt m C x t rs.length (w l))
    (left : Inside U x.raw) (right : Inside V y.raw) (eq : U = V → x.raw = y.raw)
    (deep : DeepCharge m (state x (w l)) →
      Deeper k l (fun i => (state x (w i)).raw) (fun i => (state y (w i)).raw))
    (ch : ∀ t', Descent m t' t → OpenChildren c m n d U V t') :
    PureTest c k l w (fun i => (state x (w i)).raw) (fun i => (state y (w i)).raw) := by
  intro i j lt side later
  obtain ⟨pos,_,down,atCut⟩ := reach.1
  obtain ⟨o,bnd,gi,fi⟩ := chain.edge i lt
  have sx := s.fwd (located u pos)
  have t := (h.raw.sol s).fwd q
  have sy := h.equalRun s u
  have top := (compare stableEq h s u pos).1
  have bt := reached v (Nat.le_of_lt bnd)
  have rel := (compare (spreadStable d) r t v (Nat.le_of_lt bnd)).1
  have lx := aChart.split o bnd
  have ly := z.split o bnd
  rw [gi,vt.state v rb (Nat.le_of_lt bnd)] at ly
  rw [fi,vs.state e ra (by omega)] at lx
  have x' := reached u pos
  have y' := reached sy pos
  have atStart : U = V → (state x (w l)).raw = (state y (w l)).raw := by
    intro a
    have z := eq a
    rw [z] at x'
    exact x'.sameEnd y'
  have fail : ¬ Focus c C (state x (w l)).raw (state y (w l)).raw (state a o).raw (state b o).raw :=
    fun e' => bad (Focus.undo dC h.raw s x' y' r.raw t (reached e (by omega)) bt e')
  have live := fun (z : L) k => beforeCutRed (z := z) dC p q r.raw bad x'.red k
  constructor
  case right =>
    intro arms
    apply deep
    apply Classical.byContradiction
    intro quiet
    apply fail
    apply veiledCut dC top (x'.inside left) (y'.inside right) atStart _ vs vt rel atCut live
      (t.fwd bt.red) (available v bnd)
      (seq.positions l (by rcases side with ⟨e,_⟩|⟨e,_⟩ <;> omega)).2.2.1 quiet (ch _ down)
    rcases arms with ⟨a,w⟩|⟨a,w⟩
    · have j' : j = i+1 := by omega
      rw [← a,j'] at w
      rw [← a] at pos
      rw [← a,j'] at later
      rw [← a]
      exact .inl ⟨veiledLaterBody u pos later w vs lx,ly⟩
    have j' : j = i := by omega
    rw [← a,j'] at w
    rw [← a] at pos
    rw [← a,j'] at later
    rw [← a]
    exact .inr ⟨lx,veiledLaterBody sy pos later w vt ly⟩
  intro fw fixed
  have la := (lx.operators (seq.positions (i+1) lt).2.2.1).trans (vs.operatorRed (available e (by omega)))
  have lb := (ly.operators (seq.positions i (by omega)).2.2.2).trans (vt.operatorRed (available v bnd))
  have opp := (seq.same s (i := i) (by omega)).operators
  have first := opp.trans (.eq lb.eqH)
  have mid : Below (operatorOf (state x (w i)).raw) (operatorOf (state x (w l)).raw) := by
    rcases side with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact .refl _
    exact opp.trans (seq.across _ lt).operators
  have lq : Approx (operatorOf (state b o).raw) (operatorOf (state a o).raw) := by
    obtain ⟨_,g⟩ := available v bnd
    obtain ⟨_,_,w⟩ := g.source
    have a := rel.raw
    have sol := t.fwd bt.red
    rw [w] at a sol ⊢
    generalize (state _ o).raw = A at a ⊢
    cases a with
    | erase k => exact (k sol).elim
    | app k _ => exact k
  have both : DelayedPair n (state x (w l)) (state y (w l)) (fill σ (state a o)) (fill τ (state b o)) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact leftDelay (delayed u pos (Nat.le_of_lt later) fw lx) ly
    exact rightDelay lx (delayed sy pos (Nat.le_of_lt later) (fw.above top.raw sx) ly)
  apply fail
  exact veiledDelayed dC top (x'.inside left) (y'.inside right) atStart both vs vt rel atCut live
    (t.fwd bt.red) (available v bnd)
    (seq.positions l (by rcases side with ⟨e,_⟩|⟨e,_⟩ <;> omega)).2.2.1
    (fixed.fixOp first (.eq la.eqH.symm) mid lq) (ch _ down)

end Events

end RangeH.Marks.Clock
