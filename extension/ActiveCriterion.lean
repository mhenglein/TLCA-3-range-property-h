import extension.ActiveCalls
import extension.NestedRuns

/- The middle call lies at a distance of at least k events
   from each end of a complete run, whichever way we read it. -/
namespace RangeH.Marks.Clock
open Frontier Events

variable {x y u v : Tm} {k n : Nat} {c : Aim}

def ActiveBound (x : Tm) :=
  ∃ k, 0 < k ∧ ∀ u, Inside x u → Sol u → ∀ p s, ¬ ActiveRun k u p s

theorem ActiveWitness.tied (h : ActiveWitness .interval k x y) :
    ∃ t p s, Inside x t ∧ Tied t ∧ ActiveRun k t p s := by
  obtain ⟨_,_,_,_,_,_,_,f,_,l,i,j,r,e,_,_,z,_⟩ := h
  exact ⟨_,_,_,f,intervalFailure l i j r e,z⟩

theorem activeFailure (l : Approx x y) (i : Red x u) (j : Red y v)
    (r : Approx v u) (ne : ¬ c.agrees x y u v) (hk : 0 < k) : ActiveWitness c k x y := by
  obtain ⟨n,t,a,rfl⟩ := Flow.label i (mark x) (rawMark _)
  obtain ⟨m,w,b,rfl⟩ := Flow.label j (mark y) (rawMark _)
  obtain ⟨_,z⟩ := spreadPlain r (b.plain (plainMark _)) (a.plain (plainMark _))
  rw [← rawMark x,← rawMark y] at ne
  have h := extractActive (linkMark l) (a.mono (Nat.le_max_left n m))
    (b.mono (Nat.le_max_right n m)) z ne hk
  rwa [rawMark,rawMark] at h

theorem ActiveBound.agree (h : ActiveBound x) (l : Approx x y) (i : Red x u) (j : Red y v)
    (r : Approx v u) : Sync x y ∧ Sync v u := by
  obtain ⟨_,p,w⟩ := h
  have ok (c) : Aim.agrees c x y u v := by
    apply Classical.byContradiction
    intro e
    obtain ⟨_,_,_,_,_,_,_,a,_,_,_,_,_,_,s,_,d,_⟩ := activeFailure l i j r e p
    exact w _ a s _ _ d
  exact ⟨ok .source,ok .target⟩

theorem Tied.active (h : Tied x) (hk : 0 < k) :
    ∃ a p s, Inside x a ∧ Tied a ∧ ActiveRun k a p s := by
  obtain ⟨_,l,r,e⟩ := h
  obtain ⟨a,_,b,f,g,w,i,j⟩ := sandwich l r
  have ne : ¬ Aim.interval.agrees x x b a := by
    intro m
    exact e (f.eqH.trans ((m _ i j).trans g.eqH.symm))
  exact (activeFailure (.refl _ _) w f (approxTrans i j) ne hk).tied

theorem ActiveBound.separate (h : ActiveBound x) (p : Below x y) (q : Below y x) : H x y := by
  apply Classical.byContradiction
  intro e
  obtain ⟨_,k,t⟩ := h
  obtain ⟨_,_,_,i,s,d⟩ := Tied.active ⟨_,p,q,e⟩ k
  exact t _ i s.live _ _ d

theorem Pair.active (h : Pair x y) (hk : 0 < k) :
    ∃ a b p s t, Inside x a ∧ Inside y b ∧ Pair a b ∧ Sequence (k+k) a b p s t ∧
      ActiveRun k a p s ∧ ProperRun (k+k) b p t := by
  obtain ⟨l,r,ne⟩ := h
  obtain ⟨_,_,p,q,e⟩ := r.directed
  obtain ⟨_,_,_,_,_,_,_,f,g,z,i,j,r,d,_,w⟩ :=
    activeFailure (c := .equal) l q p e ne hk
  exact ⟨_,_,_,_,_,f,g,⟨z,Directed.below ⟨_,_,j,i,r⟩,d⟩,w⟩

theorem Tied.nestedActive (h : Tied x) (margin : Nat → Nat) :
    ∃ f : Nat → Tm, f 0 = x ∧ (∀ i, Tied (f i)) ∧
      ∀ i, ∃ n u p s, Complete n (f i) u ∧ Inside u (f (i+1)) ∧
        ActiveRun (n + margin i + 1) (f (i+1)) p s := by
  let D := {t : Tm // Tied t}
  have step (i : Nat) (t : D) :
      ∃ a : D, ∃ n u p s, Complete n t.val u ∧ Inside u a.val ∧
        ActiveRun (n + margin i + 1) a.val p s := by
    obtain ⟨n,_,w⟩ := completeExists t.property.live
    obtain ⟨a,_,_,z,j,r⟩ := (t.property.congr w.1.red.eqH).active (Nat.zero_lt_succ (n + margin i))
    exact ⟨⟨a,j⟩,_,_,_,_,w,z,r⟩
  let f (i) := Nat.rec (motive := fun _ => D) ⟨x,h⟩ (fun j t => (step j t).choose) i
  exact ⟨fun i => (f i).val,rfl,fun i => (f i).property,fun i => (step i (f i)).choose_spec⟩

end RangeH.Marks.Clock
