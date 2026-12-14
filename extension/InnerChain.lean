import extension.CentredShift

/- If the operator of a central call has an expensive event of
   its own, follow that event through every comparison. -/
namespace RangeH.Marks.Clock
open L Frontier

namespace Events

variable {n k m d i j l : Nat} {x y a b : L} {rs ps : List Rank} {f g p : Nat → Nat}

private theorem outward {H : Nat → Nat → Prop} {c : Nat}
    (step : ∀ i, i < l → ∀ t, n ≤ t →
      (H i (t+c) → H (i+1) t) ∧ (H (i+1) (t+c) → H i t))
    (start : H j (n+k*c)) (hj : j ≤ l) (hi : i ≤ l) (left : j ≤ i+k) (right : i ≤ j+k) :
    ∃ t, n ≤ t ∧ H i t := by
  induction k generalizing j with
  | zero =>
    have : j = i := by omega
    exact ⟨_,Nat.le_add_right ..,this ▸ start⟩
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at start
    rcases Nat.lt_trichotomy j i with h|rfl|h
    · exact ih ((step j (by omega) _ (by omega)).1 start) (by omega) (by omega) (by omega)
    · exact ⟨_,by omega,start⟩
    cases j with
    | zero => omega
    | succ j =>
      exact ih ((step j (by omega) _ (by omega)).2 start) (by omega) (by omega) (by omega)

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

theorem Chart.innerChain (h : Link Eq x y) (s : Sol x.raw) (r : Run x rs)
    (u : Chart n rs.length ps.length x a f) (v : Chart n rs.length ps.length y b g)
    (e : Link (Spread d) b a) (q : Run b ps) (t : Sol b.raw)
    (w : Chain g f ps.length (l) p) (fire : Hot (n+k*(d+d)) (state x (p j)))
    (hk : 0 < l) (hj : j ≤ l) (i : Nat) (hi : i ≤ l) (left : j ≤ i+k) (right : i ≤ j+k) :
    Inner (state x (p i)).raw ∧ Inner (state y (p i)).raw := by
  have pos (i j) (h : Shift g f ps.length i j) : i < rs.length ∧ j < rs.length := by
    obtain ⟨z,l,rfl,rfl⟩ := h
    exact ⟨v.bound _ l,u.bound _ l⟩
  have valid : p i < rs.length := by
    by_cases l : i < l
    · exact (pos _ _ (w.edge _ l)).1
    have l : i = (i-1)+1 := by omega
    rw [l]
    exact (pos _ _ (w.edge _ (by omega))).2
  have step (i) (l : i < l) (j) (rj : n ≤ j) :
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
  obtain ⟨_,_,hot⟩ := outward (H := fun i t => Hot t (state x (p i))) step fire hj hi left right
  exact ⟨hot.inner,((Hot.same (compare stableEq h s r (Nat.le_of_lt valid)).1
    (s.fwd (located r (Nat.le_of_lt valid)))).mp hot).inner⟩

theorem innerChain (h : Link Eq x y) (s : Sol x.raw) (r : Run x rs)
    (u : Kept n rs.length ps.length x a f) (v : Kept n rs.length ps.length y b g)
    (e : Link (Spread d) b a) (q : Run b ps) (t : Sol b.raw)
    (w : Chain g f ps.length (k+k) p) (fire : Hot (n+k*(d+d)) (state x (p k)))
    (hk : 0 < k) (i : Nat) (hi : i ≤ k+k) :
    Inner (state x (p i)).raw ∧ Inner (state y (p i)).raw :=
  Chart.innerChain h s r u.chart v.chart e q t w fire (by omega) (by omega) i hi (by omega) (by omega)

end Events

end RangeH.Marks.Clock
