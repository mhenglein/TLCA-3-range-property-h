import extension.Positions

/- Match survivors by position. If an event with a sufficiently
   high score is shifted, its matches can be followed many times.
   Strict increase of both lists prevents a change of direction. -/
namespace RangeH.Marks.Clock
namespace Events

def Along (side : Bool) (i j : Nat) : Prop := if side then i < j else j < i

def Shift (f g : Nat → Nat) (m i j : Nat) := ∃ z, z < m ∧ f z = i ∧ g z = j

structure Chain (f g : Nat → Nat) (m k : Nat) (p : Nat → Nat) : Prop where
  mono : ∃ side, ∀ i j, i < j → j ≤ k → Along side (p i) (p j)
  edge : ∀ i, i < k → Shift f g m (p i) (p (i+1))

variable {k n m d l i j t : Nat} {side : Bool} {f g p c : Nat → Nat}

theorem Along.trans (h : Along side i j) (s : Along side j t) : Along side i t := by
  cases side <;> simp only [Along,if_true,Bool.false_eq_true,if_false] at * <;> omega

theorem Along.through (h : ∀ i j, i < j → j < m → f i < f j) (a : i < m) (b : j < m) :
    Along side (f i) (f j) ↔ Along side i j := by
  have e (i j) (a : i < m) (b : j < m) : f i < f j ↔ i < j := by
    constructor
    · intro w
      rcases Nat.lt_trichotomy i j with u|rfl|u
      · exact u
      · omega
      have := h _ _ u a
      omega
    exact fun w => h i j w b
  cases side
  · exact e _ _ b a
  exact e _ _ a b

theorem Chain.reverse (s : Chain f g m k p) :
    Chain g f m k (fun i => p (k-i)) := by
  obtain ⟨⟨side,h⟩,e⟩ := s
  constructor
  · refine ⟨!side,?_⟩
    intro i j a b
    have w := h (k-j) (k-i) (by omega) (by omega)
    cases side <;> exact w
  intro i a
  obtain ⟨z,l,r,t⟩ := e (k-(i+1)) (by omega)
  rw [show k-(i+1)+1 = k-i by omega] at t
  exact ⟨z,l,t,r⟩

/-- The bound loses at most d per link. -/
theorem trace (mf : ∀ i j, i < j → j < m → f i < f j)
    (mg : ∀ i j, i < j → j < m → g i < g j)
    (next : ∀ j, j < m → n ≤ c (g j) → ∃ z, z < m ∧ f z = g j)
    (drift : ∀ j, j < m → c (f j) ≤ c (g j) + d)
    (start : i < m) (diff : Along side (f i) (g i)) (fuel : n + k*d ≤ c (f i)) :
    ∃ p : Nat → Nat, p 0 = f i ∧
      (∀ a b, a < b → b ≤ k → Along side (p a) (p b)) ∧
      ∀ a, a < k → Shift f g m (p a) (p (a+1)) := by
  induction k generalizing i with
  | zero => exact ⟨fun _ => f i,rfl,by intros; omega,by intros; omega⟩
  | succ k ih =>
    rw [Nat.succ_mul] at fuel
    have prev := drift _ start
    obtain ⟨z,l,j⟩ := next _ start (by omega)
    have a : Along side i z := (Along.through mf start l).mp (j.symm ▸ diff)
    have b := (Along.through mg start l).mpr a
    rw [← j] at b
    obtain ⟨p,s,q,r⟩ := ih l b (by rw [j]; omega)
    let v : Nat → Nat := fun t => Nat.casesOn t (f i) p
    have zero : v 0 = f i := rfl
    have one : p 0 = g i := s.trans j
    refine ⟨v,zero,?_,?_⟩
    · intro a b ab bk
      cases b with
      | zero => cases ab
      | succ b =>
        cases a with
        | succ a => exact q a b (Nat.lt_of_succ_lt_succ ab) (Nat.le_of_succ_le_succ bk)
        | zero =>
          change Along side (f i) (p b)
          have d' : Along side (f i) (p 0) := by rw [one]; exact diff
          rcases Nat.eq_zero_or_pos b with rfl|l
          · exact d'
          exact d'.trans (q 0 b l (Nat.le_of_succ_le_succ bk))
    intro a e
    cases a with
    | zero => exact ⟨_,start,rfl,one.symm⟩
    | succ a => exact r a (Nat.lt_of_succ_lt_succ e)

theorem traceEither (mf : ∀ i j, i < j → j < m → f i < f j)
    (mg : ∀ i j, i < j → j < m → g i < g j)
    (next : ∀ j, j < m → n ≤ c (g j) → ∃ z, z < m ∧ f z = g j)
    (drift : ∀ j, j < m → c (f j) ≤ c (g j) + d)
    (start : i < m) (diff : f i ≠ g i) (fuel : n + k*d ≤ c (f i)) :
    ∃ p, Chain f g m k p ∧ p 0 = f i := by
  have a : ∃ side, Along side (f i) (g i) := by
    rcases Nat.lt_or_gt_of_ne diff with l|l
    · exact ⟨true,l⟩
    exact ⟨false,l⟩
  obtain ⟨side,t⟩ := a
  obtain ⟨p,z,h,e⟩ := trace mf mg next drift start t fuel
  exact ⟨p,⟨⟨side,h⟩,e⟩,z⟩

end Events

end RangeH.Marks.Clock
