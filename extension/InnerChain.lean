import extension.CentredShift

/- If the operator of a central call has an expensive event of
   its own, follow that event through every comparison. -/
namespace RangeH.Marks.Clock
open L Frontier

namespace Events

variable {n k m d i j l : Nat} {x y a b : L} {rs ps : List Rank} {f g p : Nat → Nat}

private theorem outward {H : Nat → Nat → Prop} {c : Nat}
    (step : ∀ i, i < k+k → ∀ t, n ≤ t →
      (H i (t+c) → H (i+1) t) ∧ (H (i+1) (t+c) → H i t))
    (start : H k (n+k*c)) (r : i ≤ k+k) :
    ∃ t, n ≤ t ∧ H i t := by
  have go (j) (h : j ≤ k) : H (k-j) (n+(k-j)*c) ∧ H (k+j) (n+(k-j)*c) := by
    induction j with
    | zero => exact ⟨start,start⟩
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have u : k-j = k-(j+1)+1 := by omega
      have t : n+(k-j)*c = n+(k-(j+1))*c+c := by rw [u,Nat.succ_mul,Nat.add_assoc]
      rw [t] at a b
      rw [u] at a
      exact ⟨(step (k-(j+1)) (by omega) _ (by omega)).2 a,
        (step (k+j) (by omega) _ (by omega)).1 b⟩
  rcases Nat.le_total i k with h|h
  · have a := (go (k-i) (by omega)).1
    rw [show k-(k-i) = i by omega] at a
    exact ⟨_,Nat.le_add_right ..,a⟩
  have a := (go (i-k) (by omega)).2
  rw [show k+(i-k) = i by omega] at a
  exact ⟨_,Nat.le_add_right ..,a⟩

private theorem passage (s : Sol x.raw) (e : Link Eq x y)
    (h : Split n y b) (w : Split n a z) (r : Link (Spread d) b z)
    (u : Sol a.raw) (l : n ≤ m) :
    (Hot (m+(d+d)) x → Hot m a) ∧ (Hot (m+(d+d)) a → Hot m x) := by
  have t := e.raw.sol s
  have low := Hot.shift (m := m) r (t.fwd h.1.raw)
  have hi : n ≤ m+(d+d) := by omega
  constructor
  · intro j
    exact (Hot.project w u l).mpr (low.1 ((Hot.project h t hi).mp ((Hot.same e s).mp j)))
  intro j
  exact (Hot.same e s).mpr ((Hot.project h t l).mpr (low.2 ((Hot.project w u hi).mp j)))

theorem innerChain (h : Link Eq x y) (s : Sol x.raw) (r : Run x rs)
    (u : Kept n rs.length ps.length x a f) (v : Kept n rs.length ps.length y b g)
    (e : Link (Spread d) b a) (q : Run b ps) (t : Sol b.raw)
    (w : Chain g f ps.length (k+k) p) (fire : Hot (n+k*(d+d)) (state x (p k)))
    (hk : 0 < k) (i : Nat) (hi : i ≤ k+k) :
    Inner (state x (p i)).raw ∧ Inner (state y (p i)).raw := by
  have pos (i j) (h : Shift g f ps.length i j) : i < rs.length ∧ j < rs.length := by
    obtain ⟨z,l,rfl,rfl⟩ := h
    exact ⟨v.bound _ l,u.bound _ l⟩
  have valid : p i < rs.length := by
    by_cases l : i < k+k
    · exact (pos _ _ (w.edge _ l)).1
    have l : i = (i-1)+1 := by omega
    rw [l]
    exact (pos _ _ (w.edge _ (by omega))).2
  have step (i) (l : i < k+k) (j) (rj : n ≤ j) :
      (Hot (j+(d+d)) (state x (p i)) → Hot j (state x (p (i+1)))) ∧
      (Hot (j+(d+d)) (state x (p (i+1))) → Hot j (state x (p i))) := by
    obtain ⟨j',k'⟩ := pos _ _ (w.edge _ l)
    obtain ⟨b',z,l₁,l₂⟩ := w.edge _ l
    have a := u.split _ z
    have b := v.split _ z
    rw [l₁] at b
    rw [l₂] at a
    exact passage (s.fwd (located r (Nat.le_of_lt j')))
      (compare stableEq h s r (Nat.le_of_lt j')).1 b a
      (compare (spreadStable d) e t q (Nat.le_of_lt z)).1
      (s.fwd (located r (Nat.le_of_lt k'))) rj
  obtain ⟨_,_,hot⟩ := outward (H := fun i t => Hot t (state x (p i))) step fire hi
  exact ⟨hot.inner,((Hot.same (compare stableEq h s r (Nat.le_of_lt valid)).1
    (s.fwd (located r (Nat.le_of_lt valid)))).mp hot).inner⟩

end Events

end RangeH.Marks.Clock
