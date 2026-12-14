import extension.PureCriterion
import extension.PaddedTest

/- Whenever another selected turn follows, the earlier call already
   has a lambda operator. Its open run forwards the fresh input, with
   identity applications in the padded case. -/
namespace RangeH.Marks.Clock
open Tm Frontier

variable {x y : Tm} {i j k l n : Nat} {p : Nat → Nat} {s : Nat → Tm}

namespace PaddedRows

theorem Piece.pureEdge (h : Piece x) (r : ProperRun k x p s) (edge : NextEdge k l p i j) :
    DirectCall (s l) ∧ PureSend (p j-p l) (s l) := by
  obtain ⟨lt,side,t⟩ := edge
  have a : l ≤ k := by omega
  have b : j ≤ k := by omega
  obtain ⟨u,_,step⟩ := r.1.source l a
  obtain ⟨v,e⟩ := r.1.source j b
  have path := u.later v (Nat.le_of_lt t)
  obtain ⟨⟨f,_,_,_,eq,_⟩,tower,_⟩ := h.positions r a b t
  rw [eq] at tower path step ⊢
  change Tower f at tower
  have follow := (tower.follow path e).2
  refine ⟨?_,⟨_,_,_,_,rfl,follow (.v 0),trailRed ..⟩⟩
  cases tower with
  | var => cases step with | more q => cases q
  | base | more => exact ⟨_,_,rfl⟩

theorem Piece.pureBound (h : Piece x) : PureBound x := by
  refine ⟨1,by decide,?_⟩
  intro u ins _ p s l w
  obtain ⟨_,_,edge⟩ := w.1.nextEdge (by decide)
  obtain ⟨direct,send⟩ := (h.inside ins).pureEdge w.2.1 edge
  exact w.notDirect edge send direct

theorem pureBound : PureBound (call 0) := (Piece.run .base).pureBound

end PaddedRows

namespace EtaRows
open Wrap

private theorem Piece.direct (h : Piece x) (pos : 0 < n) (r : Turns n x y)
    (e : ∃ z, Turn y z) : DirectCall x ∧ Unshared n x := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    cases r with | next q r =>
    obtain ⟨d,b⟩ := h.turn q
    rcases b with ⟨_,rfl⟩|⟨f,a,rfl,rfl,_⟩
    · cases r with
      | nil => obtain ⟨_,w⟩ := e; cases w
      | next w => cases w
    have tail : Unshared n (ap f a) := by
      by_cases z : n = 0
      · subst n; exact ⟨_,_,f,rfl,.nil _⟩
      exact (ih d (by omega) r).2
    obtain ⟨_,_,g,eq,path⟩ := tail
    cases eq
    refine ⟨⟨_,_,rfl⟩,_,_,g,rfl,?_⟩
    rw [wk,etaRen]
    exact .next (forwardsStep _ _) path

theorem Piece.pureEdge (h : Piece x) (r : ProperRun k x p s) (edge : NextEdge k l p i j) :
    DirectCall (s l) ∧ PureSend (p j-p l) (s l) := by
  obtain ⟨lt,side,t⟩ := edge
  have u := (r.1.source l (by omega)).1
  obtain ⟨v,e⟩ := r.1.source j (by omega)
  obtain ⟨d,f⟩ := (h.inside (u.inside (.refl _))).direct (by omega) (u.later v (by omega)) e
  exact ⟨d,f.pure⟩

theorem Piece.pureBound (h : Piece x) : PureBound x := by
  refine ⟨1,by decide,?_⟩
  intro u ins _ p s l w
  obtain ⟨_,_,edge⟩ := w.1.nextEdge (by decide)
  obtain ⟨direct,send⟩ := (h.inside ins).pureEdge w.2.1 edge
  exact w.notDirect edge send direct

theorem pureBound : PureBound (call 0) := (Piece.run .base).pureBound

end EtaRows

end RangeH.Marks.Clock
