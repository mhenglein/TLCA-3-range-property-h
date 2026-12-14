import extension.DemandCriterion

/- The resulting test refers only to unlabelled terms. In the
   one-sided case check an interval between two operators in
   the lower row. In the paired case compare just the central
   operators, across rows. -/
namespace RangeH.Marks.Clock
open Frontier

def ForwardRun (k : Nat) (x : Tm) (p : Nat → Nat) (s : Nat → Tm) :=
  DemandRun k x p s ∧ ForwardTest .interval k p s s

def ForwardBound (x : Tm) :=
  ∃ k, 0 < k ∧ ∀ u, Inside x u → Sol u → ∀ p s, ¬ ForwardRun k u p s

variable {x y : Tm} {k : Nat}

theorem Tied.forward (h : Tied x) (hk : 0 < k) :
    ∃ a p s, Inside x a ∧ Tied a ∧ ForwardRun k a p s := by
  obtain ⟨_,l,r,e⟩ := h
  obtain ⟨a,_,b,f,g,w,i,j⟩ := sandwich l r
  have ne : ¬ Aim.interval.agrees x x b a := by
    intro m
    exact e (f.eqH.trans ((m _ i j).trans g.eqH.symm))
  obtain ⟨_,_,_,_,_,_,_,s,_,z,u,v,k',d,_,⟨_,h,_,⟨_,_,_,sel,_⟩,ret⟩,t⟩ :=
    forwardFailure (.refl _ _) w f (approxTrans i j) ne hk
  exact ⟨_,_,_,s,intervalFailure z u v k' d,⟨h,⟨_,_,sel⟩,ret⟩,
    fun _ _ a b c e => t _ _ a b c e⟩

theorem Pair.forward (h : Pair x y) (hk : 0 < k) :
    ∃ a b p s t, Inside x a ∧ Inside y b ∧ Pair a b ∧ DemandSelection k a b p s t ∧
      ForwardTest .equal k p s t := by
  obtain ⟨l,r,ne⟩ := h
  obtain ⟨_,_,p,q,e⟩ := r.directed
  obtain ⟨_,_,_,_,_,_,_,f,g,z,i,j,r,d,_,w⟩ :=
    forwardFailure (c := .equal) l q p e ne hk
  exact ⟨_,_,_,_,_,f,g,⟨z,Directed.below ⟨_,_,j,i,r⟩,d⟩,w⟩

theorem ForwardBound.separate (h : ForwardBound x) (p : Below x y) (q : Below y x) : H x y := by
  apply Classical.byContradiction
  intro e
  obtain ⟨_,k,t⟩ := h
  obtain ⟨_,_,_,i,s,d⟩ := Tied.forward ⟨_,p,q,e⟩ k
  exact t _ i s.live _ _ d

theorem DemandBound.forward (h : DemandBound x) : ForwardBound x := by
  obtain ⟨k,p,w⟩ := h
  exact ⟨k,p,fun u j t i s r => w u j t i s r.1⟩

end RangeH.Marks.Clock
