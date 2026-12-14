import extension.VeiledSelection

/- A delayed return with a syntactically independent operator
   excludes direct calls even if the operators have no normal forms. -/
namespace RangeH.Marks.Clock
open Frontier Events

def PureRun (k l : Nat) (x : Tm) (p : Nat → Nat) (s : Nat → Tm) :=
  Earliest k l p ∧ ProperRun k x p s ∧ (Uses (s l) ∨ ∀ i, i ≤ k → Inner (s i)) ∧
    (∃ d z, RowFrom l (k-l) d s z) ∧ Hole.NoReturn (s l) ∧ PureTest .interval k l p s s

def PureBound (x : Tm) :=
  ∃ k, 0 < k ∧ ∀ u, Inside x u → Sol u → ∀ p s l, ¬ PureRun k l u p s

variable {x y u v : Tm} {k l i j : Nat} {c : Aim}

theorem pureFailure (l : Approx x y) (i : Red x u) (j : Red y v)
    (r : Approx v u) (ne : ¬ c.agrees x y u v) (hk : 0 < k) : PureWitness c k x y := by
  obtain ⟨n,t,a,rfl⟩ := Flow.label i (mark x) (rawMark _)
  obtain ⟨m,w,b,rfl⟩ := Flow.label j (mark y) (rawMark _)
  obtain ⟨_,z⟩ := spreadPlain r (b.plain (plainMark _)) (a.plain (plainMark _))
  rw [← rawMark x,← rawMark y] at ne
  have h := extractPure (linkMark l) (a.mono (Nat.le_max_left n m))
    (b.mono (Nat.le_max_right n m)) z ne hk
  rwa [rawMark,rawMark] at h

theorem Deeper.diagonal {s t} (w : Deeper k l s t) (e : ∀ i, i ≤ k → s i = t i)
    (le : l ≤ k) : Deeper k l s s := by
  obtain ⟨a,d,z,b,f,r,t',g⟩ := w
  refine ⟨fun i j => ⟨(a i j).1,(a i j).1⟩,d,z,b,f,r,⟨?_,t'.2⟩,g⟩
  intro i h
  rw [e _ (by omega)]
  exact t'.1 i h

/-- A second run with a different value in H supplies a call
    between every two neighbouring selected calls. -/
def Crosses (k : Nat) (x : Tm) (p : Nat → Nat) (s : Nat → Tm) :=
  ∃ (t : Tm) (q : Nat → Nat), ¬ H x t ∧ (∀ i j, i < k → j < k → (q i < q j ↔ p i < p j)) ∧
    ∀ i, i < k → q i ≤ p i ∧ q i ≤ p (i+1) ∧
      ∃ z, Turns (q i) t z ∧ (∃ u, Turn z u) ∧ Bridge (s i) z (s (i+1))

theorem Interleaved.crosses {p s t} (w : Interleaved k u v p s t)
    (e : ∀ i, i ≤ k → s i = t i) (r : Red x v) (d : ¬ Aim.interval.agrees x y u v) :
    Crosses k x p s := by
  obtain ⟨q,j,b⟩ := w
  apply Classical.byContradiction
  intro no
  apply d
  intro z l h
  apply Classical.byContradiction
  intro ne
  refine no ⟨z,q,fun a => ne (r.eqH.symm.trans a),j,?_⟩
  intro i f
  obtain ⟨a,c,m⟩ := b i f
  rw [e _ (Nat.le_of_lt f)]
  exact ⟨a,c,m _ l h⟩

theorem Tied.crosses (h : Tied x) (hk : 0 < k) :
    ∃ a p s l, Inside x a ∧ Tied a ∧ Crosses k a p s ∧ PureRun k l a p s := by
  obtain ⟨_,l,r,e⟩ := h
  obtain ⟨a,_,b,f,g,w,i,j⟩ := sandwich l r
  have ne : ¬ Aim.interval.agrees x x b a := by
    intro m
    exact e (f.eqH.trans ((m _ i j).trans g.eqH.symm))
  obtain ⟨_,_,_,_,_,s,t,m,ins,_,same,z,u,v,k',d,_,alt,⟨seq,early,h,_,act,⟨_,_,_,sel,_⟩,ret⟩,test⟩ :=
    pureFailure (.refl _ _) w f (approxTrans i j) ne hk
  have le : m ≤ k := by rcases early.1 with w|w <;> omega
  have atAll (i) (b : i ≤ k) : s i = t i := by
    obtain ⟨l,r,_⟩ := seq.positions i b
    rw [same rfl] at l
    exact l.sameEnd r
  exact ⟨_,_,_,_,ins,intervalFailure z u v k' d,
    alt.crosses atAll (by rw [same rfl]; exact v) d,early,h,
    act.imp_right (fun w i a => (w i a).1),⟨_,_,sel⟩,ret,
    fun i j a b c => ⟨(test i j a b c).1,fun e =>
      ((test i j a b c).2 (by rwa [← atAll m le])).diagonal atAll le⟩⟩

theorem Tied.pure (h : Tied x) (hk : 0 < k) :
    ∃ a p s l, Inside x a ∧ Tied a ∧ PureRun k l a p s := by
  obtain ⟨_,_,_,_,i,t,_,w⟩ := h.crosses hk
  exact ⟨_,_,_,_,i,t,w⟩

theorem Pair.pure (h : Pair x y) (hk : 0 < k) :
    ∃ a b p s t l, Inside x a ∧ Inside y b ∧ Pair a b ∧ SentSelection k l a b p s t ∧
      PureTest .equal k l p s t := by
  obtain ⟨l,r,ne⟩ := h
  obtain ⟨_,_,p,q,e⟩ := r.directed
  obtain ⟨_,_,_,_,_,_,_,_,f,g,_,z,i,j,r,d,_,_,w⟩ :=
    pureFailure (c := .equal) l q p e ne hk
  exact ⟨_,_,_,_,_,_,f,g,⟨z,Directed.below ⟨_,_,j,i,r⟩,d⟩,w⟩

theorem PureBound.separate (h : PureBound x) (p : Below x y) (q : Below y x) : H x y := by
  apply Classical.byContradiction
  intro e
  obtain ⟨_,k,t⟩ := h
  obtain ⟨_,_,_,_,i,s,d⟩ := Tied.pure ⟨_,p,q,e⟩ k
  exact t _ i s.live _ _ _ d

theorem Unshared.pure (h : Unshared i x) : PureSend i x := by
  obtain ⟨_,_,_,e,r⟩ := h
  exact ⟨_,_,_,_,e,r,.refl _⟩

theorem Deeper.notDirect {s t} (w : Deeper k l s t) (le : l ≤ k) : ¬ DirectCall (s l) := by
  rintro ⟨_,_,eq⟩
  obtain ⟨_,_,_,e,p⟩ := (w.1 l le).1
  rw [eq] at e
  cases e
  cases p

theorem PureTest.sent {p s t} (h : PureTest c k l p s t) : SendTest c k l p s t := by
  intro i j lt side later
  obtain ⟨r,e⟩ := h i j lt side later
  refine ⟨r,fun d w => (e ?_).notDirect (by omega) d⟩
  exact w.imp (fun a => ⟨a.1,a.2.pure⟩) (fun b => ⟨b.1,b.2.pure⟩)

theorem PureRun.sent {p s} (w : PureRun k l x p s) : SentRun k l x p s :=
  ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2.sent⟩

theorem SentBound.pure (b : SentBound x) : PureBound x := by
  obtain ⟨_,k,t⟩ := b
  exact ⟨_,k,fun u i s p z l h => t u i s p z l h.sent⟩

theorem PureRun.deeper {p s} (w : PureRun k l x p s) (b : NextEdge k l p i j)
    (h : PureSend (p j-p l) (s l)) : Deeper k l s s := by
  apply (w.2.2.2.2.2 i j b.1 b.2.1 b.2.2).2
  rcases b.2.1 with ⟨a,_⟩|⟨a,_⟩
  · exact .inl ⟨a,h⟩
  exact .inr ⟨a,h⟩

theorem PureRun.notDirect {p s} (w : PureRun k l x p s) (b : NextEdge k l p i j)
    (h : PureSend (p j-p l) (s l)) : ¬ DirectCall (s l) :=
  (w.deeper b h).notDirect (by rcases w.1.1 with a|a <;> omega)

end RangeH.Marks.Clock
