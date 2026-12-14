import extension.SentSelection

/- The single-term interval test and paired operator test for a
   delayed return. They apply independently of the centred test. -/
namespace RangeH.Marks.Clock
open Frontier Events

def SentRun (k l : Nat) (x : Tm) (p : Nat → Nat) (s : Nat → Tm) :=
  Earliest k l p ∧ ProperRun k x p s ∧ (Uses (s l) ∨ ∀ i, i ≤ k → Inner (s i)) ∧
    (∃ d z, RowFrom l (k-l) d s z) ∧ Hole.NoReturn (s l) ∧ SendTest .interval k l p s s

def SentBound (x : Tm) :=
  ∃ k, 0 < k ∧ ∀ u, Inside x u → Sol u → ∀ p s l, ¬ SentRun k l u p s

variable {x y u v : Tm} {k l i j : Nat} {c : Aim}

theorem sentFailure (l : Approx x y) (i : Red x u) (j : Red y v)
    (r : Approx v u) (ne : ¬ c.agrees x y u v) (hk : 0 < k) : SentWitness c k x y := by
  obtain ⟨n,t,a,rfl⟩ := Flow.label i (mark x) (rawMark _)
  obtain ⟨m,w,b,rfl⟩ := Flow.label j (mark y) (rawMark _)
  obtain ⟨_,z⟩ := spreadPlain r (b.plain (plainMark _)) (a.plain (plainMark _))
  rw [← rawMark x,← rawMark y] at ne
  have h := extractSent (linkMark l) (a.mono (Nat.le_max_left n m))
    (b.mono (Nat.le_max_right n m)) z ne hk
  rwa [rawMark,rawMark] at h

theorem Tied.sent (h : Tied x) (hk : 0 < k) :
    ∃ a p s l, Inside x a ∧ Tied a ∧ SentRun k l a p s := by
  obtain ⟨_,l,r,e⟩ := h
  obtain ⟨a,_,b,f,g,w,i,j⟩ := sandwich l r
  have ne : ¬ Aim.interval.agrees x x b a := by
    intro m
    exact e (f.eqH.trans ((m _ i j).trans g.eqH.symm))
  obtain ⟨_,_,_,_,_,s,t,m,ins,_,same,z,u,v,k',d,_,⟨seq,early,h,_,act,⟨_,_,_,sel,_⟩,ret⟩,test⟩ :=
    sentFailure (.refl _ _) w f (approxTrans i j) ne hk
  have atM : s m = t m := by
    obtain ⟨l,r,_⟩ := seq.positions m (by rcases early.1 with w|w <;> omega)
    rw [same rfl] at l
    exact l.sameEnd r
  exact ⟨_,_,_,_,ins,intervalFailure z u v k' d,early,h,
    act.imp_right (fun w i a => (w i a).1),⟨_,_,sel⟩,ret,
    fun i j a b c => ⟨(test i j a b c).1,fun direct e =>
      (test i j a b c).2 direct (by rwa [← atM])⟩⟩

theorem Pair.sent (h : Pair x y) (hk : 0 < k) :
    ∃ a b p s t l, Inside x a ∧ Inside y b ∧ Pair a b ∧ SentSelection k l a b p s t ∧
      SendTest .equal k l p s t := by
  obtain ⟨l,r,ne⟩ := h
  obtain ⟨_,_,p,q,e⟩ := r.directed
  obtain ⟨_,_,_,_,_,_,_,_,f,g,_,z,i,j,r,d,_,w⟩ :=
    sentFailure (c := .equal) l q p e ne hk
  exact ⟨_,_,_,_,_,_,f,g,⟨z,Directed.below ⟨_,_,j,i,r⟩,d⟩,w⟩

theorem SentBound.separate (h : SentBound x) (p : Below x y) (q : Below y x) : H x y := by
  apply Classical.byContradiction
  intro e
  obtain ⟨_,k,t⟩ := h
  obtain ⟨_,_,_,_,i,s,d⟩ := Tied.sent ⟨_,p,q,e⟩ k
  exact t _ i s.live _ _ _ d

end RangeH.Marks.Clock
