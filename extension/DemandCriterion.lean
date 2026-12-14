import extension.DemandCalls

/- Consequences for all representatives and for both ends of a
   diagram. Only the lower source needs to satisfy the bound. -/
namespace RangeH.Marks.Clock
open Frontier Events

def DemandRun (k : Nat) (x : Tm) (p : Nat → Nat) (s : Nat → Tm) :=
  ActiveRun k x p s ∧ (∃ d z, DemandRow k d s z) ∧ Hole.NoReturn (s k)

variable {x y u v : Tm} {k n : Nat} {c : Aim}

def DemandBound (x : Tm) :=
  ∃ k, 0 < k ∧ ∀ u, Inside x u → Sol u → ∀ p s, ¬ DemandRun k u p s

theorem DemandWitness.tied (h : DemandWitness .interval k x y) :
    ∃ t p s, Inside x t ∧ Tied t ∧ DemandRun k t p s := by
  obtain ⟨_,_,_,_,_,_,_,f,_,l,i,j,r,e,_,_,z,_,⟨d,w,_,q,_⟩,u⟩ := h
  exact ⟨_,_,_,f,intervalFailure l i j r e,z,⟨_,_,q⟩,u⟩

theorem forwardFailure (l : Approx x y) (i : Red x u) (j : Red y v)
    (r : Approx v u) (ne : ¬ c.agrees x y u v) (hk : 0 < k) : ForwardWitness c k x y := by
  obtain ⟨n,t,a,rfl⟩ := Flow.label i (mark x) (rawMark _)
  obtain ⟨m,w,b,rfl⟩ := Flow.label j (mark y) (rawMark _)
  obtain ⟨_,z⟩ := spreadPlain r (b.plain (plainMark _)) (a.plain (plainMark _))
  rw [← rawMark x,← rawMark y] at ne
  have h := extractForward (linkMark l) (a.mono (Nat.le_max_left n m))
    (b.mono (Nat.le_max_right n m)) z ne hk
  rwa [rawMark,rawMark] at h

theorem demandFailure (l : Approx x y) (i : Red x u) (j : Red y v)
    (r : Approx v u) (ne : ¬ c.agrees x y u v) (hk : 0 < k) : DemandWitness c k x y := by
  obtain ⟨_,_,_,_,_,_,_,f,g,z,p,q,o,e,s,d,_⟩ := forwardFailure l i j r ne hk
  exact ⟨_,_,_,_,_,_,_,f,g,z,p,q,o,e,s,d⟩

theorem DemandBound.agree (h : DemandBound x) (l : Approx x y) (i : Red x u) (j : Red y v)
    (r : Approx v u) : Sync x y ∧ Sync v u := by
  obtain ⟨_,p,w⟩ := h
  have ok (c) : Aim.agrees c x y u v := by
    apply Classical.byContradiction
    intro e
    obtain ⟨_,_,_,_,_,_,_,a,_,_,_,_,_,_,s,_,d,_,⟨_,_,_,f,_⟩,e'⟩ := demandFailure l i j r e p
    exact w _ a s _ _ ⟨d,⟨_,_,f⟩,e'⟩
  exact ⟨ok .source,ok .target⟩

theorem Tied.demand (h : Tied x) (hk : 0 < k) :
    ∃ a p s, Inside x a ∧ Tied a ∧ DemandRun k a p s := by
  obtain ⟨_,l,r,e⟩ := h
  obtain ⟨a,_,b,f,g,w,i,j⟩ := sandwich l r
  have ne : ¬ Aim.interval.agrees x x b a := by
    intro m
    exact e (f.eqH.trans ((m _ i j).trans g.eqH.symm))
  exact (demandFailure (.refl _ _) w f (approxTrans i j) ne hk).tied

theorem DemandBound.separate (h : DemandBound x) (p : Below x y) (q : Below y x) : H x y := by
  apply Classical.byContradiction
  intro e
  obtain ⟨_,k,t⟩ := h
  obtain ⟨_,_,_,i,s,d⟩ := Tied.demand ⟨_,p,q,e⟩ k
  exact t _ i s.live _ _ d

theorem Pair.demand (h : Pair x y) (hk : 0 < k) :
    ∃ a b p s t, Inside x a ∧ Inside y b ∧ Pair a b ∧ DemandSelection k a b p s t := by
  obtain ⟨l,r,ne⟩ := h
  obtain ⟨_,_,p,q,e⟩ := r.directed
  obtain ⟨_,_,_,_,_,_,_,f,g,z,i,j,r,d,_,w⟩ :=
    demandFailure (c := .equal) l q p e ne hk
  exact ⟨_,_,_,_,_,f,g,⟨z,Directed.below ⟨_,_,j,i,r⟩,d⟩,w⟩

theorem Tied.nestedDemand (h : Tied x) (margin : Nat → Nat) :
    ∃ f : Nat → Tm, f 0 = x ∧ (∀ i, Tied (f i)) ∧
      ∀ i, ∃ n u p s, Complete n (f i) u ∧ Inside u (f (i+1)) ∧
        DemandRun (n + margin i + 1) (f (i+1)) p s := by
  let D := {t : Tm // Tied t}
  have step (i : Nat) (t : D) :
      ∃ a : D, ∃ n u p s, Complete n t.val u ∧ Inside u a.val ∧
        DemandRun (n + margin i + 1) a.val p s := by
    obtain ⟨n,_,w⟩ := completeExists t.property.live
    obtain ⟨a,_,_,z,j,r⟩ := (t.property.congr w.1.red.eqH).demand (Nat.zero_lt_succ (n + margin i))
    exact ⟨⟨a,j⟩,_,_,_,_,w,z,r⟩
  let f (i) := Nat.rec (motive := fun _ => D) ⟨x,h⟩ (fun j t => (step j t).choose) i
  exact ⟨fun i => (f i).val,rfl,fun i => (f i).property,fun i => (step i (f i)).choose_spec⟩

end RangeH.Marks.Clock
