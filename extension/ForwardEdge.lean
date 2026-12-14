import extension.ShiftArgument

/- A selected neighbour later in the computation is at one end
   of an edge. The centre is at the other end. -/
namespace RangeH.Marks.Clock
open L Frontier

def ForwardTest (c : Aim) (k : Nat) (p : Nat → Nat) (s t : Nat → Tm) :=
  ∀ i j, i < k+k → (i = k ∧ j = i+1 ∨ i+1 = k ∧ j = i) → p k < p j →
    Forwards (p j - p k) (s k) →
    ¬ StableEdge c (operatorOf (s i)) (operatorOf (s (i+1))) (operatorOf (s k)) (operatorOf (t k))

namespace Events
variable {x y a b t : L} {k d n m : Nat} {rs ps qs : List Rank} {c : Aim} {C : Tm → Tm}
  {w f g : Nat → Nat} {U V : Tm}

theorem forwardEdge (h : Link Eq x y) (s : Sol x.raw)
    (p : Flow n x a) (q : Flow n y b) (r : Link (Spread d) b a)
    (u : Run x rs) (v : Run b ps) (e : Run a qs) (len : ps.length = qs.length)
    (l : Kept n rs.length ps.length x a f) (z : Kept n rs.length ps.length y b g)
    (chain : Chain g f ps.length (k+k) w)
    (seq : Sequence (k+k) x.raw y.raw w (fun i => (state x (w i)).raw)
      (fun i => (state y (w i)).raw))
    (dC : Slot C) (bad : ¬ Focus c C x.raw y.raw a.raw b.raw)
    (reach : LastAt m C x t rs.length (w k))
    (left : Inside U x.raw) (right : Inside V y.raw)
    (ch : ∀ t', Descent m t' t → Children c m n d U V t') :
    ForwardTest c k w (fun i => (state x (w i)).raw) (fun i => (state y (w i)).raw) := by
  intro i j lt side later fw fixed
  obtain ⟨pos,_,down,atCut⟩ := reach.1
  obtain ⟨o,bnd,gi,fi⟩ := chain.edge i lt
  have sx := s.fwd (located u pos)
  have t := (h.raw.sol s).fwd q.raw
  have sy := h.equalRun s u
  have top := (compare stableEq h s u pos).1
  have bt := reached v (Nat.le_of_lt bnd)
  have rel := (compare (spreadStable d) r t v (Nat.le_of_lt bnd)).1
  have lx := l.split o bnd
  have ly := z.split o bnd
  rw [gi] at ly
  rw [fi] at lx
  have la := lx.operators (seq.positions (i+1) lt).2.2.1
  have lb := ly.operators (seq.positions i (by omega)).2.2.2
  have opp := (seq.same s (i := i) (by omega)).operators
  have first := opp.trans (.eq lb.eqH)
  have mid : Below (operatorOf (state x (w i)).raw) (operatorOf (state x (w k)).raw) := by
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
  have both : RightFlow n (state x (w k)) (state a o) ∧
      RightFlow n (state y (w k)) (state b o) := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rightLater u pos (Nat.le_of_lt later) fw lx,rightHere ly⟩
    exact ⟨rightHere lx,rightLater sy pos (Nat.le_of_lt later) (fw.above top.raw sx) ly⟩
  have x' := reached u pos
  have y' := reached sy pos
  apply bad
  apply Focus.undo dC h.raw s x' y' r.raw t (reached e (by omega)) bt
  exact shiftRight dC top (x'.inside left) (y'.inside right) both.1 both.2 rel atCut
    (fun _ k => beforeCut dC p q r.raw bad x'.red k) (t.fwd bt.red)
    (seq.positions k (by omega)).2.2.1 (fixed.fixOp first (.eq la.eqH.symm) mid lq) (ch _ down)

end Events

end RangeH.Marks.Clock
