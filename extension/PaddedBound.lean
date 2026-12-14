import extension.PaddedPieces
import extension.SentArgument

/- Any two nonidentity pre-event positions in one run are
   connected by a tower of identity applications on the input.
   Both exposed operators have normal forms. -/
namespace RangeH.Marks.Clock.PaddedRows
open Tm Frontier

variable {x y f a : Tm} {n k : Nat} {p : Nat → Nat} {s : Nat → Tm}

theorem Tower.follow (h : Tower f) (r : Turns n (ap f a) y) (e : ∃ z, Turn y z) :
    Tower (operatorOf y) ∧
    ∀ t, Turns n (ap (wk f) t) (ap (wk (operatorOf y)) (trail n t)) := by
  induction n generalizing f a with
  | zero =>
    cases r
    exact ⟨h,fun _ => .nil _⟩
  | succ n ih =>
    cases r with | next q r =>
    cases h with
    | var => cases q with | more w => cases w
    | base =>
      cases (Turn.beta (lam (ap (v 0) (v 1))) a).unique q
      cases r with
      | nil => obtain ⟨_,w⟩ := e; cases w
      | next w => cases w
    | more g =>
      cases (wrapTurn _ _).unique q
      obtain ⟨b,u⟩ := ih g r
      refine ⟨b,fun t => ?_⟩
      rw [wk,wrapRen,← trailFront]
      exact .next (wrapTurn _ _) (u _)

theorem Piece.follow (h : Piece x) (d : ¬ IdentityCall x) (l : 0 < n)
    (r : Turns n x y) (e : ∃ z, Turn y z) :
    Sends n x ∧ Tower (operatorOf x) ∧ Tower (operatorOf y) := by
  have first : ∃ f a, x = ap f a ∧ Tower f := by
    cases r with
    | nil => omega
    | next q r =>
      rcases (h.turn q).2 with z|⟨_,rfl⟩|w
      · exact (d z).elim
      · cases r with
        | nil => obtain ⟨_,w⟩ := e; cases w
        | next w => cases w
      exact w
  obtain ⟨f,a,rfl,t⟩ := first
  obtain ⟨u,w⟩ := t.follow r e
  exact ⟨⟨_,_,_,_,rfl,w (v 0),trailRed _ _⟩,t,u⟩

theorem Piece.positions (h : Piece x) (r : ProperRun k x p s) {l j}
    (a : l ≤ k) (b : j ≤ k) (t : p l < p j) :
    Sends (p j-p l) (s l) ∧ Tower (operatorOf (s l)) ∧ Tower (operatorOf (s j)) := by
  have f := (r.1.source l a).1
  obtain ⟨g,e⟩ := r.1.source j b
  exact (h.inside (f.inside (.refl _))).follow (r.2 l a) (by omega) (f.later g (by omega)) e

theorem Piece.edge (h : Piece x) (r : ProperRun k x p s) (i j l : Nat) (b : i < k)
    (w : i = l ∧ j = i+1 ∨ i+1 = l ∧ j = i) (t : p l < p j) :
    Sends (p j-p l) (s l) ∧ OneClass (operatorOf (s i)) (operatorOf (s (i+1))) := by
  obtain ⟨e,f,g⟩ := h.positions r (by omega) (by omega) t
  rcases w with ⟨rfl,_⟩|⟨_,rfl⟩
  · exact ⟨e,f.single _⟩
  exact ⟨e,g.single _⟩

theorem bound :
    ∀ u, Inside (call 0) u → Sol u → ∀ p s, ProperRun 1 u p s → ∀ i j l, i < 1 →
      (i = l ∧ j = i+1 ∨ i+1 = l ∧ j = i) → p l < p j →
      Sends (p j-p l) (s l) ∧ OneClass (operatorOf (s i)) (operatorOf (s (i+1))) :=
  fun _ h _ _ _ => ((Piece.run .base).inside h).edge

end RangeH.Marks.Clock.PaddedRows
