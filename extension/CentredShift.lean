import extension.RankSpread

/- Trace the shift in both directions from the same event.
   The first edge on each side must point the same way when
   read in the direction of the comparison. -/
namespace RangeH.Marks.Clock
open L Frontier
namespace Events

variable {side : Bool} {i j k l n d m : Nat} {f g p q : Nat → Nat}
  {x y a b : L} {rs ps : List Rank}

private theorem joinAt
    (u : ∀ i j, i < j → j ≤ k → Along side (p i) (p j))
    (v : ∀ i j, i < j → j ≤ k → Along (!side) (q i) (q j))
    (w : ∀ i, i < k → Shift g f m (p i) (p (i+1)))
    (z : ∀ i, i < k → Shift f g m (q i) (q (i+1)))
    (e : q 0 = p 0) :
    ∃ t, Chain g f m (k+k) t ∧ t k = p 0 := by
  let t (i : Nat) := if i ≤ k then q (k-i) else p (i-k)
  have left (i) (l : i ≤ k) : t i = q (k-i) := if_pos l
  have right (i) (l : k ≤ i) : t i = p (i-k) := by
    rcases Nat.eq_or_lt_of_le l with rfl|h
    · rw [left _ l,Nat.sub_self,e]
    exact if_neg (by omega)
  have before (i j) (h : i < j) (r : j ≤ k) : Along side (t i) (t j) := by
    rw [left _ r,left _ (by omega)]
    have s := v (k-j) (k-i) (by omega) (by omega)
    cases side <;> exact s
  have after (i j) (h : i < j) (a : k ≤ i) (r : j ≤ k+k) : Along side (t i) (t j) := by
    rw [right _ a,right _ (by omega)]
    exact u _ _ (by omega) (by omega)
  refine ⟨t,⟨⟨side,?_⟩,?_⟩,by rw [right _ (by omega),Nat.sub_self]⟩
  · intro i j h r
    by_cases a : j ≤ k
    · exact before i j h a
    by_cases b : k ≤ i
    · exact after i j h b r
    exact (before i k (by omega) (by omega)).trans (after k j (by omega) (by omega) r)
  intro i h
  by_cases l : i < k
  · rw [left _ (by omega),left _ (by omega)]
    obtain ⟨j,d,jf,jg⟩ := z (k-(i+1)) (by omega)
    rw [show k-(i+1)+1 = k-i by omega] at jg
    exact ⟨_,d,jg,jf⟩
  rw [right _ (by omega),right _ (by omega),show i+1-k = i-k+1 by omega]
  exact w _ (by omega)

theorem Chart.drift (h : Link Eq x y) (s : Sol x.raw) (r : Run x rs)
    (u : Chart n rs.length m x a f) (v : Chart n rs.length m y b g)
    (e : ∀ t, t < m → Spread d (score b t) (score a t)) (t) (a : t < m) :
    height (score x (g t)) ≤ height (score x (f t)) + (d+d) ∧
      height (score x (f t)) ≤ height (score x (g t)) + (d+d) := by
  have same : score x (g t) = score y (g t) :=
    (compare stableEq h s r (Nat.le_of_lt (v.bound _ a))).2 (v.bound _ a)
  rw [same,v.rank _ a,u.rank _ a]
  exact (e t a).heights

theorem centredShift (h : Link Eq x y) (s : Sol x.raw) (r : Run x rs)
    (u : Kept n rs.length m x a f) (v : Kept n rs.length m y b g)
    (e : ∀ t, t < m → Spread d (score b t) (score a t))
    (l : i < rs.length) (big : n + k*(d+d) ≤ height (score x i))
    (neq : ∀ t, t < m → f t = i → g t = i → False) :
    ∃ p, Chain g f m (k+k) p ∧ p k = i := by
  let c (i) := height (score x i)
  have same (t) (d : t < rs.length) : score x t = score y t :=
    (compare stableEq h s r (Nat.le_of_lt d)).2 d
  have edge (t) (a : t < m) : c (g t) ≤ c (f t) + (d+d) ∧ c (f t) ≤ c (g t) + (d+d) := by
    exact Chart.drift h s r u.chart v.chart e t a
  have forward (t) (b : t < m) (z : n ≤ c (f t)) :=
    v.all _ (u.bound _ b) (by rwa [← same _ (u.bound _ b)])
  have back (t) (b : t < m) (z : n ≤ c (g t)) :=
    u.all _ (v.bound _ b) z
  obtain ⟨t,lt,et⟩ := v.all i l (by rw [← same _ l]; omega)
  obtain ⟨j,lj,ej⟩ := u.all i l (by omega)
  obtain ⟨side,z⟩ : ∃ side, Along side (g t) (f t) := by
    have d : f t ≠ g t := fun a => neq t lt (a.trans et) et
    rcases Nat.lt_or_gt_of_ne d with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩
  have rev : Along (!side) (f j) (g j) := by
    have b : Along side (f j) (f t) := by rwa [ej,← et]
    have b := (Along.through v.mono lj lt).mpr ((Along.through u.mono lj lt).mp b)
    rw [et] at b
    rw [ej]
    cases side <;> exact b
  obtain ⟨p,a,b,w⟩ := trace (k := k) (c := c) (d := d+d) v.mono u.mono
    forward (fun t h => (edge t h).1) lt z (by rw [et]; exact big)
  obtain ⟨q,a',b',w'⟩ := trace (k := k) (c := c) (d := d+d) u.mono v.mono
    back (fun t h => (edge t h).2) lj rev (by rw [ej]; exact big)
  rw [et] at a
  rw [ej] at a'
  obtain ⟨f,g,h⟩ := joinAt b b' w w' (a'.trans a.symm)
  exact ⟨f,g,h.trans a⟩

end Events

end RangeH.Marks.Clock
