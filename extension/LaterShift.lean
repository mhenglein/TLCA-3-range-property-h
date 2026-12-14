import extension.DelayedCut

/- From the first high mismatch we can always trace towards
   later computation, even when just one arm has full coverage. -/
namespace RangeH.Marks.Clock
open L Frontier
namespace Events

variable {i j k l m n d : Nat} {f g p c : Nat → Nat}

def Rising (f g : Nat → Nat) (m k i : Nat) :=
  ∃ p : Nat → Nat, p 0 = i ∧ (∀ a b, a < b → b ≤ k → p a < p b) ∧
    ∀ a, a < k → Shift f g m (p a) (p (a+1))

theorem fromHere (mf : ∀ a b, a < b → b < m → f a < f b)
    (mg : ∀ a b, a < b → b < m → g a < g b)
    (drift : ∀ j, j < m → c (f j) ≤ c (g j) + d)
    (next : ∀ t, t < m → f j ≤ g t → n ≤ c (g t) → ∃ z, z < m ∧ f z = g t)
    (start : j < m) (diff : f j < g j) (fuel : n+k*d ≤ c (f j)) :
    Rising f g m k (f j) := by
  let u := fun t => f (j+t)
  let v := fun t => g (j+t)
  have tail (t) (r : t < m-j) (big : n ≤ c (v t)) : ∃ z, z < m-j ∧ u z = v t := by
    have ord : g j ≤ g (j+t) := by
      cases t with
      | zero => exact Nat.le_refl _
      | succ => exact Nat.le_of_lt (mg _ _ (by omega) (by omega))
    have le := Nat.le_trans (Nat.le_of_lt diff) ord
    obtain ⟨z,h,a⟩ := next _ (by omega : j+t < m) le big
    have low : j ≤ z := by
      apply Nat.le_of_not_gt
      intro e
      exact Nat.not_le_of_lt (mf _ _ e start) (by rw [a]; exact le)
    exact ⟨z-j,by omega,by unfold u v; rwa [Nat.add_sub_of_le low]⟩
  obtain ⟨p,e,h,w⟩ := trace (f := u) (g := v) (m := m-j) (side := true) (c := c) (i := 0)
    (fun _ _ _ _ => mf _ _ (by omega) (by omega))
    (fun _ _ _ _ => mg _ _ (by omega) (by omega))
    tail (fun _ _ => drift _ (by omega)) (by omega) diff fuel
  refine ⟨p,e,h,?_⟩
  intro a l
  obtain ⟨z,t,r,s⟩ := w a l
  exact ⟨j+z,by omega,r,s⟩

def Covers (f c : Nat → Nat) (n l m : Nat) :=
  ∀ j i, j < m → f j ≤ i → i < l → n ≤ c i → ∃ t, t < m ∧ f t = i

theorem riseEither (mf : ∀ a b, a < b → b < m → f a < f b)
    (mg : ∀ a b, a < b → b < m → g a < g b)
    (bf : ∀ t, t < m → f t < l) (bg : ∀ t, t < m → g t < l)
    (edge : ∀ t, t < m → c (g t) ≤ c (f t)+d ∧ c (f t) ≤ c (g t)+d)
    (pf : Covers f c n l m) (pg : Covers g c n l m)
    (lt : i < l) (big : n+k*d ≤ c i) (neq : ∀ t, t < m → f t = i → g t = i → False)
    (first : ∃ t, t < m ∧ f t = i) : Rising f g m k i ∨ Rising g f m k i := by
  obtain ⟨t,a,rfl⟩ := first
  rcases Nat.lt_trichotomy (f t) (g t) with h|h|h
  · exact .inl (fromHere mf mg (fun t b => (edge t b).2)
      (fun j u e => pf _ _ a e (bg j u)) a h big)
  · exact (neq _ a rfl h.symm).elim
  obtain ⟨j,b,e⟩ := pg _ _ a (Nat.le_of_lt h) lt (by omega)
  have tj : t < j := (Along.through (side := true) mg a b).mp (by rw [e]; exact h)
  have w := mf t j tj b
  right
  rw [← e]
  exact fromHere mg mf (fun t b => (edge t b).1)
    (fun t u h => pg _ _ b h (bf _ u)) b (by rw [e]; exact w) (by rw [e]; exact big)

end Events


/-- The least event in time occurs at one end in comparison order. -/
def Earliest (k l : Nat) (p : Nat → Nat) :=
  (l = 0 ∨ l = k) ∧ ∀ i, i ≤ k → i ≠ l → p l < p i

namespace Events

variable {i j k l m n d : Nat} {f g p : Nat → Nat} {x y a b : L} {rs ps qs : List Rank}

theorem atEnd (r : Rising f g m k i ∨ Rising g f m k i) :
    ∃ p l, Chain g f m k p ∧ Earliest k l p ∧ p l = i := by
  rcases r with ⟨q,e,h,w⟩|⟨q,e,h,w⟩
  · have z : Chain f g m k q := ⟨⟨true,h⟩,w⟩
    refine ⟨_,k,z.reverse,⟨.inr rfl,?_⟩,by rw [Nat.sub_self,e]⟩
    intro j l d
    exact h _ _ (by omega) (by omega)
  exact ⟨_,0,⟨⟨true,h⟩,w⟩,⟨.inl rfl,fun _ a b => h _ _ (by omega) a⟩,e⟩

theorem laterShift (h : Link Eq x y) (s : Sol x.raw) (r : Run x rs)
    (u : Window n rs.length m x a f) (v : Window n rs.length m y b g)
    (cover : Full n rs.length m x f ∨ Full n rs.length m y g)
    (e : ∀ t, t < m → Spread d (score b t) (score a t))
    (l : i < rs.length) (big : n + k*(d+d) ≤ height (score x i))
    (neq : ∀ t, t < m → f t = i → g t = i → False) :
    ∃ p l, Chain g f m k p ∧ Earliest k l p ∧ p l = i := by
  let c (i) := height (score x i)
  have same (t) (d : t < rs.length) : score x t = score y t :=
    (compare stableEq h s r (Nat.le_of_lt d)).2 d
  have edge (t) (a : t < m) : c (g t) ≤ c (f t) + (d+d) ∧ c (f t) ≤ c (g t) + (d+d) := by
    exact Chart.drift h s r u.chart v.chart e t a
  have pg : Covers g c n rs.length m := by
    intro j t j' ge r' b
    exact v.left _ _ j' ge r' (by rwa [← same _ r'])
  apply atEnd
  rcases cover with z|z
  · exact riseEither u.chart.mono v.chart.mono u.chart.bound v.chart.bound edge
      u.left pg l big neq (z i l (by omega))
  exact Or.symm (riseEither v.chart.mono u.chart.mono v.chart.bound u.chart.bound
    (fun t a => (edge t a).symm) pg u.left l big (fun _ a b c => neq _ a c b)
    (z i l (by rw [← same _ l]; omega)))

theorem Routes.windows (h : Routes n x y a b)
    (u : Run x rs) (v : Run y rs) (w : Run a qs) (e : Run b ps) (len : ps.length = qs.length) :
    ∃ f g, Window n rs.length ps.length x a f ∧ Window n rs.length ps.length y b g ∧
      (Full n rs.length ps.length x f ∨ Full n rs.length ps.length y g) ∧
      Split n (state x rs.length) (state a ps.length) ∧
      Split n (state y rs.length) (state b ps.length) := by
  rcases h with ⟨p,q⟩|⟨p,q⟩
  · obtain ⟨_,d,j⟩ := p.window u w
    obtain ⟨_,l⟩ := projection q v e
    rw [← len] at d j
    exact ⟨_,_,d,fullWindow l,.inr l.all,j,finish v q e⟩
  obtain ⟨_,d⟩ := projection p u w
  obtain ⟨_,l,j⟩ := q.window v e
  have z := finish u p w
  rw [← len] at d z
  exact ⟨_,_,fullWindow d,l,.inl d.all,z,j⟩

end Events

end RangeH.Marks.Clock
