import extension.SentCriterion

/- The operator may contain the fresh variable in places that do
   not matter in H. The argument itself still has to compute it. -/
namespace RangeH.Marks.Clock
open Tm Wrap Frontier

def SeparateReturn (n : Nat) (x : Tm) :=
  ∃ f a g u w, x = ap f a ∧ Turns n (ap (wk f) (v 0)) (ap g u) ∧
    Red u (v 0) ∧ H g (wk w)

def NextEdge (k l : Nat) (p : Nat → Nat) (i j : Nat) :=
  i < k ∧ (i = l ∧ j = i+1 ∨ i+1 = l ∧ j = i) ∧ p l < p j

variable {x y : Tm} {k l i j n : Nat} {p : Nat → Nat} {s t : Nat → Tm}

theorem Earliest.nextEdge (e : Earliest k l p) (h : 0 < k) : ∃ i j, NextEdge k l p i j := by
  rcases e.1 with rfl|rfl
  · exact ⟨0,1,h,.inl ⟨rfl,rfl⟩,e.2 _ h (by omega)⟩
  exact ⟨l-1,l-1,by omega,.inr ⟨by omega,rfl⟩,e.2 _ (by omega) (by omega)⟩

theorem SeparateReturn.sends (e : SeparateReturn n x) : Sends n x := by
  obtain ⟨_,_,_,_,_,rfl,u,v,_⟩ := e
  exact ⟨_,_,_,_,rfl,u,v⟩

theorem SeparateReturn.operators (e : SeparateReturn n x) (w : Turns n x y)
    (l : ∃ z, Turn x z) (r : ∃ z, Turn y z) : H (operatorOf x) (operatorOf y) := by
  obtain ⟨f,a,g,u,t,rfl,p,q,h⟩ := e
  have j := p.subst (push a v)
  change Turns n (ap (inst (wk f) a) a) (ap (inst g a) (inst u a)) at j
  rw [inst_wk] at j
  cases w.sameEnd j
  have rel : H (inst g a) (inst (wk t) a) :=
    (Red.beta g a).eqH.symm.trans (((H.abs h).app (.refl _)).trans (Red.beta _ _).eqH)
  rw [inst_wk] at rel
  obtain ⟨_,first⟩ := l
  obtain ⟨_,last⟩ := r
  have op : H g (wk (inst g a)) := h.trans (rel.symm.mapRen Nat.succ)
  have same : H (eta f) (eta (inst g a)) := p.red.lam.eqH.trans (.abs (.app op q.eqH))
  exact first.eta.symm.trans (same.trans last.eta)

theorem OrderedRun.sentOp (o : OrderedRun k x p s) (b : NextEdge k l p i j)
    (h : SeparateReturn (p j-p l) (s l)) : H (operatorOf (s i)) (operatorOf (s (i+1))) := by
  obtain ⟨u',c,d⟩ := b
  obtain ⟨a,u⟩ := o.source l (by omega)
  obtain ⟨r,v⟩ := o.source j (by omega)
  have e := h.operators (a.later r (Nat.le_of_lt d)) u v
  rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  exact e.symm

theorem SentRun.different (w : SentRun k l x p s) (b : NextEdge k l p i j)
    (h : Sends (p j-p l) (s l)) :
    ∃ u, Below (operatorOf (s i)) u ∧ Below u (operatorOf (s (i+1))) ∧ ¬ H (operatorOf (s i)) u := by
  apply Classical.byContradiction
  intro bad
  apply (w.2.2.2.2.2 i j b.1 b.2.1 b.2.2).1 h
  exact fun u e d => Classical.byContradiction fun z => bad ⟨u,e,d,z⟩

theorem SentRun.transfer (w : SentRun k l x p s) (b : NextEdge k l p i j)
    (h : SeparateReturn (p j-p l) (s l)) : Tied (operatorOf (s l)) := by
  have a := w.2.1.1.sentOp b h
  obtain ⟨_,l,r,d⟩ := w.different b h.sends
  have e : Tied (operatorOf (s i)) := ⟨_,l,r.trans (.eq a.symm),d⟩
  rcases b.2.1 with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact e
  exact e.congr a

theorem SendTest.pair (w : SendTest .equal k l p s t) (b : NextEdge k l p i j)
    (seq : Sequence k x y p s t) (a : Sol x)
    (h : Sends (p j-p l) (s l))
    (d : i = l ∧ SeparateReturn (p j-p l) (s l) ∨ i+1 = l ∧ SeparateReturn (p j-p l) (t l)) :
    Pair (operatorOf (s l)) (operatorOf (t l)) := by
  have pos : l ≤ k := by have := b.1; have := b.2.1; omega
  refine ⟨operatorApprox (seq.shape l pos) (a.fwd (seq.positions _ pos).1.red),
    ?_,(w i j b.1 b.2.1 b.2.2).1 h⟩
  have e := (seq.across _ b.1).operators
  rcases d with ⟨rfl,l⟩|⟨rfl,r⟩
  · exact e.trans (.eq ((seq.both a).1.sentOp b l).symm)
  exact (Below.eq ((seq.both a).2.sentOp b r).symm).trans e


theorem SentRun.notDirect (w : SentRun k l x p s) (b : NextEdge k l p i j)
    (h : Unshared (p j-p l) (s l)) : ¬ DirectCall (s l) := by
  intro d
  apply (w.2.2.2.2.2 i j b.1 b.2.1 b.2.2).2 d
  rcases b.2.1 with ⟨a,_⟩|⟨a,_⟩
  · exact .inl ⟨a,h⟩
  exact .inr ⟨a,h⟩

end RangeH.Marks.Clock
