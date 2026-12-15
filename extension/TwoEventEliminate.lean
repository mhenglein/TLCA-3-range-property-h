import extension.TwoEventWindows

/- A finite alternative over the natural numbers. The two sides
   use only whole copies, even when a ratio is needed in the proof. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Grid

abbrev Price := Nat → Nat

namespace Eliminate
variable {α : Type}
abbrev Form (α : Type) := α → Price → Int

def mix (a b : Nat) (k h : Price) : Price := fun i => a*k i + b*h i

def Linear (f : Form α) :=
  ∀ x a b k h, f x (mix a b k h) = (a : Int)*f x k + (b : Int)*f x h

def sum (f : Form α) (s : List α) (k : Price) := (s.map (fun x => f x k)).sum

theorem combine {f : Form α} (l : Linear f) : Linear (sum f) := by
  intro s a b k h
  induction s with
  | nil => simp [sum]
  | cons x s i =>
    simp only [sum,List.map_cons,List.sum_cons,l x a b k h,Int.mul_add] at *
    omega

private theorem chain {a b c r s t : Int} (u : 0 < r) (v : 0 < s) (w : 0 < t)
    (i : a*s ≤ b*r) (j : b*t ≤ c*s) : a*t ≤ c*r := by
  apply Int.le_of_mul_le_mul_right _ v
  calc
    a*t*s = a*s*t := Int.mul_right_comm ..
    _ ≤ b*r*t := Int.mul_le_mul_of_nonneg_right i (Int.le_of_lt w)
    _ = b*t*r := Int.mul_right_comm ..
    _ ≤ c*s*r := Int.mul_le_mul_of_nonneg_right j (Int.le_of_lt u)
    _ = c*r*s := Int.mul_right_comm ..

/-- Largest positive ratio with a positive denominator, using
    cross multiplication throughout. -/
private theorem largest {xs : List α} (a b : α → Int)
    (e : ∃ x ∈ xs, 0 < a x ∧ 0 < b x) :
    ∃ x ∈ xs, 0 < a x ∧ 0 < b x ∧ ∀ y ∈ xs, 0 < a y → 0 < b y →
      a y * b x ≤ a x * b y := by
  induction xs with
  | nil => simp at e
  | cons u xs i =>
    by_cases h : ∃ x ∈ xs, 0 < a x ∧ 0 < b x
    · obtain ⟨x,d,p,q,t⟩ := i h
      by_cases z : 0 < a u ∧ 0 < b u ∧ a x * b u < a u * b x
      · refine ⟨u,List.mem_cons_self ..,z.1,z.2.1,?_⟩
        intro y m f g
        rcases List.mem_cons.mp m with rfl | l
        · exact Int.le_refl _
        exact chain g q z.2.1 (t _ l f g) (Int.le_of_lt z.2.2)
      refine ⟨x,List.mem_cons_of_mem _ d,p,q,?_⟩
      intro y m f g
      rcases List.mem_cons.mp m with rfl | l
      · exact Int.le_of_not_gt (fun k => z ⟨f,g,k⟩)
      exact t _ l f g
    obtain ⟨x,m,p,q⟩ := e
    rcases List.mem_cons.mp m with rfl | l
    · refine ⟨_,List.mem_cons_self ..,p,q,?_⟩
      intro y m f g
      rcases List.mem_cons.mp m with rfl | l
      · exact Int.le_refl _
      exact (h ⟨_,l,f,g⟩).elim
    exact (h ⟨_,l,p,q⟩).elim

def copies (s : List α) : Nat → List α
  | 0 => []
  | n+1 => s ++ copies s n

private theorem scale (f : Form α) (s : List α) (k : Price) (a : Nat) :
    sum f (copies s a) k = (a : Int) * sum f s k := by
  induction a with
  | zero => simp [sum,copies]
  | succ n i =>
    simp only [copies,sum,List.map_append,List.sum_append,Int.natCast_succ,Int.add_mul,
      Int.one_mul] at *
    omega

private theorem goodCopies {s : List α} {p : α → Prop} (h : ∀ x ∈ s, p x) (a : Nat) :
    ∀ x ∈ copies s a, p x := by
  induction a with
  | zero => simp [copies]
  | succ n i =>
    intro x d
    exact (List.mem_append.mp d).elim (h x) (i x)

def merge (f : Form α) (d : Price) (x y : List α) :=
  copies x (-sum f y d).toNat ++ copies y (sum f x d).toNat

def pool (f : Form α) (d : Price) (A : List (List α)) :=
  (A ++ A.flatMap fun x => A.map (merge f d x)).filter fun s => decide (0 ≤ sum f s d)

private theorem joined (f : Form α) (d k : Price) {x y : List α}
    (i : 0 ≤ sum f x d) (j : sum f y d ≤ 0) :
    sum f (merge f d x y) k = (-sum f y d)*sum f x k + sum f x d*sum f y k := by
  have h : ∀ a b : List α, sum f (a++b) k = sum f a k + sum f b k := by
    intros; simp [sum]
  rw [merge,h,scale,scale,Int.toNat_of_nonneg (show 0 ≤ -sum f y d by omega),
    Int.toNat_of_nonneg i]

private theorem keep {f : Form α} {A : List (List α)} {d : Price}
    {P : α → Prop} {ds : List Price}
    (safe : ∀ s ∈ A, (∀ x ∈ s, P x) ∧ ∀ h ∈ ds, 0 ≤ sum f s h) :
    ∀ s ∈ pool f d A, (∀ x ∈ s, P x) ∧ ∀ h ∈ d::ds, 0 ≤ sum f s h := by
  intro s m
  obtain ⟨m,z⟩ := List.mem_filter.mp m
  have ok : (∀ x ∈ s, P x) ∧ ∀ h ∈ ds, 0 ≤ sum f s h := by
    rcases List.mem_append.mp m with g|g
    · exact safe _ g
    obtain ⟨x,i,j⟩ := List.mem_flatMap.mp g
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp j
    constructor
    · intro a l
      exact (List.mem_append.mp l).elim (goodCopies (safe x i).1 _ _)
        (goodCopies (safe y k).1 _ _)
    intro h l
    have u : ∀ a b : List α, sum f (a++b) h = sum f a h + sum f b h := by
      intros; simp [sum]
    rw [merge,u,scale,scale]
    exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) ((safe x i).2 h l))
      (Int.mul_nonneg (Int.natCast_nonneg _) ((safe y k).2 h l))
  refine ⟨ok.1,fun h l => ?_⟩
  rcases List.mem_cons.mp l with rfl | g
  · exact of_decide_eq_true z
  exact ok.2 _ g

def Hit (f : Form α) (A : List (List α)) :=
  ∀ k : Price, 1 ≤ k 2 → ∃ s ∈ A, 0 < sum f s k

private theorem step {f : Form α} {A : List (List α)} (l : Linear f)
    (h : Hit f A) (d : Price) : Hit f (pool f d A) := by
  intro k pos
  obtain ⟨y,m,p⟩ := h k pos
  by_cases q : 0 ≤ sum f y d
  · exact ⟨y,List.mem_filter.mpr ⟨List.mem_append_left _ m,decide_eq_true q⟩,p⟩
  obtain ⟨z,n,u,v,r⟩ := largest (xs := A) (fun s => sum f s k) (fun s => -sum f s d)
    ⟨y,m,p,by omega⟩
  have pos' : 1 ≤ mix (-sum f z d).toNat (sum f z k).toNat k d 2 := by
    unfold mix
    have := Nat.mul_pos (show 0 < (-sum f z d).toNat by omega) pos
    omega
  obtain ⟨x,i,j⟩ := h _ pos'
  rw [combine l,Int.toNat_of_nonneg (Int.le_of_lt v),Int.toNat_of_nonneg (Int.le_of_lt u)] at j
  have a : 0 ≤ sum f x d := by
    apply Int.le_of_not_gt
    intro e
    have b : 0 < sum f x k := by
      apply Int.lt_of_not_ge
      intro o
      have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt v) o
      have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt u) (Int.le_of_lt e)
      omega
    have g := r _ i b (by omega)
    rw [Int.mul_comm (sum f x k),Int.mul_neg] at g
    omega
  have b := Int.neg_nonneg.mp (Int.le_of_lt v)
  refine ⟨merge f d x z,List.mem_filter.mpr ⟨List.mem_append_right _
    (List.mem_flatMap.mpr ⟨x,i,List.mem_map.mpr ⟨z,n,rfl⟩⟩),decide_eq_true ?_⟩,?_⟩
  · rw [joined _ _ _ a b,Int.neg_mul,Int.mul_comm (sum f x d)]
    omega
  rw [joined _ _ _ a b,Int.mul_comm (sum f x d)]
  exact j

/-- The same list of witnesses suffices for finitely many auxiliary
    prices, with strict positivity for any designated admissible one. -/
theorem simultaneous {f : Form α} {A : List α} {P : α → Prop} (l : Linear f)
    (e : ∀ x ∈ A, P x) (h : ∀ k : Price, 1 ≤ k 2 → ∃ x ∈ A, 0 < f x k)
    {t : Price} (p : 1 ≤ t 2) (ds : List Price) :
    ∃ s : List α, (∀ x ∈ s, P x) ∧ (∀ k ∈ ds, 0 ≤ sum f s k) ∧ 0 < sum f s t := by
  have aux (ds : List Price) : ∃ B, Hit f B ∧
      ∀ s ∈ B, (∀ x ∈ s, P x) ∧ ∀ k ∈ ds, 0 ≤ sum f s k := by
    induction ds with
    | nil =>
      refine ⟨A.map (fun x => [x]),?_,?_⟩
      · intro k i
        obtain ⟨x,m,r⟩ := h k i
        exact ⟨[x],List.mem_map.mpr ⟨x,m,rfl⟩,by simpa [sum]⟩
      intro s m
      obtain ⟨x,g,rfl⟩ := List.mem_map.mp m
      simp [e x g]
    | cons d ds i =>
      obtain ⟨B,w,r⟩ := i
      exact ⟨_,step l w d,keep r⟩
  obtain ⟨B,w,r⟩ := aux ds
  obtain ⟨s,m,q⟩ := w t p
  exact ⟨_,(r s m).1,(r s m).2,q⟩

end Eliminate
end RangeH.Marks.Clock.TwoEvent.History.Grid
