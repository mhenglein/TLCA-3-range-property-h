import extension.EtaPieces

/- Between any two pre-event positions reached from a piece,
   the earlier one forwards to the later one, and both operators
   have normal forms. -/
namespace RangeH.Marks.Clock
open Tm Frontier Wrap
namespace EtaRows

variable {x y z : Tm} {m n : Nat}

theorem Piece.follow (h : Piece x) (p : Turns (n+1) x y) (e : ∃ z, Turn y z) :
    Forwards (n+1) x ∧ Tower (operatorOf x) ∧ Tower (operatorOf y) := by
  induction n generalizing x with
  | zero =>
    cases p with | next q r =>
    cases r
    rcases (h.turn q).2 with ⟨_,rfl⟩|⟨f,a,rfl,rfl,t⟩
    · obtain ⟨_,e⟩ := e; cases e
    refine ⟨⟨_,_,wk f,rfl,?_⟩,.more t,t⟩
    rw [wk,etaRen]
    exact .next (forwardsStep _ _) (.nil _)
  | succ n ih =>
    cases p with | next q r =>
    obtain ⟨b,d⟩ := h.turn q
    rcases d with ⟨_,rfl⟩|⟨f,a,rfl,rfl,t⟩
    · cases r with | next e => cases e
    obtain ⟨⟨_,_,g,l,k⟩,_,v⟩ := ih b r
    cases l
    refine ⟨⟨_,_,g,rfl,?_⟩,.more t,v⟩
    rw [wk,etaRen]
    exact .next (forwardsStep _ _) k

theorem Piece.visits (h : Piece x) (u : Turns m x y) (v : Turns n x z)
    (l : m < n) (e : ∃ t, Turn z t) :
    Forwards (n-m) y ∧ Tower (operatorOf y) ∧ Tower (operatorOf z) := by
  induction u generalizing n with
  | nil =>
    cases n with
    | zero => omega
    | succ => exact h.follow v e
  | next q _ ih =>
    cases v with
    | nil => omega
    | next k a =>
      cases q.unique k
      rw [Nat.succ_sub_succ]
      exact ih (h.turn q).1 a (by omega)

theorem Tower.stable {t u} (a : Tower x) (b : Tower t) (e : Approx t u) (c y) :
    StableEdge c x y t u := by
  obtain ⟨_,p,n,_⟩ := a.normal
  obtain ⟨_,q,m,_⟩ := b.normal
  cases c with
  | equal => exact (syncOfNormal q m e).eqH
  | source => exact syncOfNormal q m e
  | interval => exact oneClassOfNormal p n
  | target =>
    exact ⟨oneClassOfNormal p n,fun _ _ l w _ => syncOfNormal (redNormalAbove p n l) n w⟩

theorem Piece.excludes {p s t c} (h : Piece x) (o : OrderedRun (1+1) x p s)
    (e : Approx (operatorOf (s 1)) (operatorOf (t 1))) : ¬ ForwardTest c 1 p s t := by
  intro test
  obtain ⟨side,w⟩ := o.order
  have a := o.source 0 (by decide)
  have b := o.source 1 (by decide)
  have c := o.source 2 (by decide)
  cases side with
  | true =>
    have l : p 1 < p 2 := w 1 2 (by decide) (by decide)
    obtain ⟨f,g,_⟩ := h.visits b.1 c.1 l c.2
    exact test 1 2 (by decide) (.inl ⟨rfl,rfl⟩) l f (g.stable g e _ _)
  | false =>
    have l : p 1 < p 0 := w 0 1 (by decide) (by decide)
    obtain ⟨f,d,g⟩ := h.visits b.1 a.1 l a.2
    exact test 0 0 (by decide) (.inr ⟨rfl,rfl⟩) l f (g.stable d e _ _)

theorem forwardBound : ForwardBound (call 0) := by
  refine ⟨1,by decide,?_⟩
  rintro u i _ p s ⟨⟨⟨⟨o,_⟩,_⟩,_⟩,t⟩
  exact ((Piece.run .base).inside i).excludes o (.refl _ _) t

theorem strictImprovement : ∃ x, Closed x ∧ ForwardBound x ∧ ¬ DemandBound x :=
  ⟨_,callClosed 0,forwardBound,noBound⟩


theorem Piece.agree {u v} (h : Piece x) (l : Approx x y) (p : Red x u) (q : Red y v)
    (r : Approx v u) : Sync x y ∧ Sync v u := by
  have ok (c) : Aim.agrees c x y u v := by
    apply Classical.byContradiction
    intro no
    obtain ⟨_,_,_,_,_,s,t,i,_,_,_,_,_,_,a,⟨w,b,_⟩,test⟩ :=
      forwardFailure l p q r no (Nat.zero_lt_succ 0)
    have sol := a.fwd (w.positions 1 (by decide)).1.red
    have d := w.shape 1 (by decide)
    have step := (w.positions 1 (by decide)).2.2.1
    generalize e : s 1 = f at sol d step
    generalize z : t 1 = g at d
    have k : Approx (operatorOf (s 1)) (operatorOf (t 1)) := by
      rw [e,z]
      cases d with
      | erase m => exact (m sol).elim
      | app l _ => exact l
      | var | abs => obtain ⟨_,j⟩ := step; cases j
    exact (h.inside i).excludes b.1.1 k test
  exact ⟨ok .source,ok .target⟩

end EtaRows

end RangeH.Marks.Clock
