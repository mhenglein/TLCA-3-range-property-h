import extension.VeiledChildren

/- If exposing the operator encounters no high event with a required
   call, its entire run can be followed on the auxiliary term. -/
namespace RangeH.Marks.Clock.Events
open L Frontier

def DeepCharge (m : Nat) (x : L) := ∃ j z, Nest m (j+1) x z ∧ Required z

theorem DeepCharge.inner {m : Nat} {x : L} (h : DeepCharge m x) : Hot m x := by
  obtain ⟨_,_,n,_⟩ := h
  cases n with
  | inner r i b _ => exact ⟨_,_,_,_,_,rfl,r,i,b⟩

theorem DeepCharge.charge {m : Nat} {x : L} (h : DeepCharge m x) : Charge m x := by
  obtain ⟨_,_,n,w⟩ := h
  exact ⟨_,_,n,w⟩

theorem quietShadow {p : Rank} {a x t : L} {m : Nat} {C : Tm → Tm} {rs : List Rank}
    (s : Slot C) {b : L} (k : Link Eq b x) (o : Link Eq b t)
    (e : Sync (C b.raw) (C x.raw)) (l : Sol b.raw)
    (h : ¬ DeepCharge m (ap p x a)) (r : Run x rs) :
    ∃ u v, Descent m u t ∧ Link Eq v (state x rs.length) ∧ Link Eq v u ∧
      Sync (C v.raw) (C (state x rs.length).raw) ∧ Sol v.raw := by
  obtain ⟨ps,d⟩ := runExists l
  cases (k.equalRun l d).unique r
  have quiet (i) (a : i < rs.length) : Quiet m (state b i) := by
    intro high _ j
    obtain ⟨w,g⟩ := compare stableEq k l d (Nat.le_of_lt a)
    change m ≤ height (score b i) at high
    rw [g a] at high
    obtain ⟨_,_,n,v⟩ := j.above w (l.fwd (located d (Nat.le_of_lt a)))
    exact h ⟨_,_,.inner r a high n,v⟩
  obtain ⟨_,down,v,f,g,w⟩ := quietRun o l d quiet (fun t _ => advance m t)
  have last := (Focus.along s k.raw l (reached d (Nat.le_refl _))
    (reached r (Nat.le_refl _))).mp e
  exact ⟨_,_,down,linkTrans f (compare stableEq k l d (Nat.le_refl _)).1,g,
    (s.sync f.raw w).trans last,(Sync.eqH w).symm.sol (l.fwd (located d (Nat.le_refl _)))⟩

end RangeH.Marks.Clock.Events
