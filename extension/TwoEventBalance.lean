import extension.TwoEventEliminate

/- Simultaneous witnesses on the live positions of the chosen pruning. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Grid
open Eliminate

abbrev Entry := Word × Word

def excess (z : Entry) (k : Price) : Int :=
  2*(cost k (upper z.1) : Int) - cost k (lower z.1) - cost k (upper z.2)

private theorem linearCost (k h : Price) (a b) (p : Word) :
    cost (mix a b k h) p = a * cost k p + b * cost h p := by
  induction p with
  | nil => simp [cost]
  | cons i w e =>
    simp only [cost,List.map_cons,List.sum_cons,mix,Nat.mul_add] at *
    omega

theorem excessLinear : Linear excess := by
  intro z a b k h
  simp only [excess,linearCost,Int.natCast_add,Int.natCast_mul,Int.mul_sub,Int.mul_add]
  simp only [Int.mul_left_comm (a : Int) 2,Int.mul_left_comm (b : Int) 2]
  omega

def letters (z : Entry) := lower z.1 ++ upper z.1 ++ upper z.2

private theorem zeroCost (k : Price) (p : Word) (e : ∀ i ∈ p, k i = 0) : cost k p = 0 := by
  induction p with
  | nil => rfl
  | cons i p t =>
    have a := t (fun j h => e j (List.mem_cons_of_mem _ h))
    unfold cost at *
    simp [a,e i (List.mem_cons_self ..)]

private theorem vanishes (s : List Entry) (k : Price)
    (e : ∀ i ∈ s.flatMap letters, k i = 0) : sum excess s k = 0 := by
  induction s with
  | nil => rfl
  | cons z s t =>
    simp only [List.flatMap_cons,List.mem_append] at e
    have a := t (fun j h => e j (.inr h))
    have b : ∀ i ∈ lower z.1, k i = 0 := fun i h =>
      e i (.inl (List.mem_append_left _ (List.mem_append_left _ h)))
    have c : ∀ i ∈ upper z.1, k i = 0 := fun i h =>
      e i (.inl (List.mem_append_left _ (List.mem_append_right _ h)))
    have d : ∀ i ∈ upper z.2, k i = 0 := fun i h => e i (.inl (List.mem_append_right _ h))
    unfold sum at *
    rw [List.map_cons,List.sum_cons,a]
    simp [excess,zeroCost k _ b,zeroCost k _ c,zeroCost k _ d]

def axis (j : Nat) : Price := fun i => if i = j then 1 else 0

private theorem allPrices (s : List Entry) (w : Word) (c : ∀ i ∈ s.flatMap letters, i ∈ w)
    (h : ∀ i ∈ w, 0 ≤ sum excess s (axis i)) (p : 0 < sum excess s (axis 2)) :
    ∀ k : Price, 1 ≤ k 2 → 0 < sum excess s k := by
  have law := Eliminate.combine excessLinear s
  have aux (v : Word) (k : Price) (e : ∀ i ∈ w, i ∉ v → k i = 0) : 0 ≤ sum excess s k := by
    induction v generalizing k with
    | nil =>
      rw [vanishes s k (fun i a => e i (c i a) (by simp))]
      exact Int.le_refl _
    | cons i v r =>
      by_cases u : i ∈ w
      · let g : Price := fun j => if j = i then 0 else k j
        have t := r g (by
          intro j m n
          by_cases b : j = i
          · simp [g,b]
          exact (if_neg b).trans (e j m (by simp [b,n])))
        have b : k = mix (k i) 1 (axis i) g := by
          funext j
          by_cases a : j = i <;> simp [mix,axis,a,g]
        rw [b,law]
        exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (h i u))
          (Int.mul_nonneg (Int.natCast_nonneg _) t)
      exact r k (fun j m n => e j m (by
        have : j ≠ i := fun h => u (h ▸ m)
        simp [this,n]))
  intro k i
  let g : Price := fun j => k j - axis 2 j
  have b : k = mix 1 1 (axis 2) g := by
    funext j
    by_cases a : j = 2 <;> simp [mix,axis,a,g] <;> omega
  have y := aux w g (fun _ m n => (n m).elim)
  rw [b,law]
  omega

private def pairs : L → L → List Entry
  | .v p _, .v q _ => [(p.log,q.log)]
  | .lam p x, .lam q y => (p.log,q.log) :: pairs x y
  | .ap p x a, .ap q y b => (p.log,q.log) :: (pairs x y ++ pairs a b)
  | _,_ => []

private theorem listed {x y p q} (h : Seen x y p q) : (p,q) ∈ pairs x y := by
  induction h <;> simp_all [pairs]

def Admitted (R : Word → Word → Prop) (x y : L) (z : Entry) :=
  Seen x y z.1 z.2 ∧ Extend R z.1 z.2

/-- All prices now share the same multiset of positions. -/
theorem balance {R : Word → Word → Prop} {x y u : L} (t : Test R x y)
    (g : Match Eq u x) (h : Sync u.raw x.raw) :
    ∃ s : List Entry, (∀ z ∈ s, Admitted R u y z) ∧
      ∀ k : Price, 1 ≤ k 2 → 0 < sum excess s k := by
  classical
  let A := (pairs u y).filter fun z => decide (Admitted R u y z)
  have a : ∀ z ∈ A, Admitted R u y z :=
    fun _ d => of_decide_eq_true (List.mem_filter.mp d).2
  have b : ∀ k : Price, 1 ≤ k 2 → ∃ z ∈ A, 0 < excess z k := by
    intro k j
    obtain ⟨p,q,i,v,l⟩ := t u g h k j
    refine ⟨(p,q),List.mem_filter.mpr ⟨listed i,decide_eq_true ⟨i,v⟩⟩,?_⟩
    simp only [excess]
    omega
  let w := A.flatMap letters
  obtain ⟨s,m,f,d⟩ := Eliminate.simultaneous (P := fun z => z ∈ A) excessLinear (fun _ k => k) b
    (t := axis 2) (by decide) (w.map axis)
  refine ⟨s,fun z j => a _ (m z j),allPrices s w ?_ ?_ d⟩
  · intro i r
    obtain ⟨z,l,k⟩ := List.mem_flatMap.mp r
    exact List.mem_flatMap.mpr ⟨z,m z l,k⟩
  exact fun i j => f _ (List.mem_map.mpr ⟨i,j,rfl⟩)

end RangeH.Marks.Clock.TwoEvent.History.Grid
