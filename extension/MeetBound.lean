import extension.NoLattice

namespace RangeH.Spaced
open Tm Frontier

/-- In a preorder with bottom and at most four indices, an incomparable
    pair leaves room for at most one common lower index besides bottom. -/
theorem finiteMeetIndex {n : Nat} (hn : n ≤ 4) (v : Fin n → Tm)
    (z : Fin n) (least : ∀ q, Below (v z) (v q)) (i j : Fin n) :
    ∃ k, ∀ q, Below (v q) (v k) ↔ Below (v q) (v i) ∧ Below (v q) (v j) := by
  by_cases ij : Below (v i) (v j)
  · exact ⟨i,fun _ => ⟨fun h => ⟨h,.trans h ij⟩,And.left⟩⟩
  by_cases ji : Below (v j) (v i)
  · exact ⟨j,fun _ => ⟨fun h => ⟨.trans h ji,h⟩,And.right⟩⟩
  let low (q) := Below (v q) (v i) ∧ Below (v q) (v j)
  have other {q} (h : low q) : q ≠ i ∧ q ≠ j :=
    ⟨fun e => ij (e ▸ h.2),fun e => ji (e ▸ h.1)⟩
  by_cases existsK : ∃ k, low k ∧ k ≠ z
  · obtain ⟨k,hk,kz⟩ := existsK
    refine ⟨k,fun q => ⟨fun h => ⟨.trans h hk.1,.trans h hk.2⟩,fun h => ?_⟩⟩
    have neq : i ≠ j := fun e => ij (e ▸ (Below.refl (v i)))
    have hz := other (q := z) ⟨least i,least j⟩
    have hq := other (q := q) h
    have h' := other hk
    have eq : q = z ∨ q = k := by omega
    rcases eq with rfl|rfl
    · exact least k
    · exact .refl _
  · refine ⟨z,fun q => ⟨fun h => ⟨.trans h (least i),.trans h (least j)⟩,fun h => ?_⟩⟩
    have eq : q = z := Classical.byContradiction fun ne => existsK ⟨q,h,ne⟩
    rw [eq]
    exact .refl _

theorem meetSizeBound {f : Tm} {n : Nat} (r : ExactRange f n) (bad : ¬ HasMeets f) :
    5 ≤ n := by
  by_cases h5 : 5 ≤ n
  · exact h5
  exfalso
  apply bad
  obtain ⟨_,v,hit,_,cover⟩ := r
  intro x y hx hy
  obtain ⟨i,hi⟩ := cover x hx
  obtain ⟨j,hj⟩ := cover y hy
  obtain ⟨z,hz⟩ := cover bot co
  have least : ∀ q, Below (v z) (v q) := by
    intro q
    obtain ⟨u,hu,hq⟩ := hit q
    exact (Below.congr hz hq).mp ((leastOutput f).2 u hu)
  obtain ⟨k,hk⟩ := finiteMeetIndex (by omega) v z least i j
  obtain ⟨m,hm,hmk⟩ := hit k
  refine ⟨m,hm,fun q hq => ?_⟩
  obtain ⟨l,hl⟩ := cover q hq
  rw [Below.congr hl hmk, Below.congr hl hi, Below.congr hl hj]
  exact hk l

end RangeH.Spaced

#print axioms RangeH.Spaced.meetSizeBound
