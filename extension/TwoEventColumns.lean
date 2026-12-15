import extension.TwoEventBalance

/- The same list witnesses every consecutive midpoint inequality. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Grid
open Eliminate

def readAt : Nat → Nat → Word → Word
  | 0, _, p => p
  | n+1, 0, p => readAt n 0 (lower p)
  | n+1, i+1, p => readAt n i (upper p)

def priceAt : Nat → Nat → Price → Price
  | 0, _, k => k
  | n+1, 0, k => fee (priceAt n 0 k) false
  | n+1, i+1, k => fee (priceAt n i k) true

theorem readCost (k : Price) (n i : Nat) (p : Word) :
    cost k (readAt n i p) = cost (priceAt n i k) p := by
  induction n generalizing i p with
  | zero => rfl
  | succ n t => cases i <;> simp only [readAt,priceAt,t,total,lower,upper]

theorem readTwo (k : Price) (n i : Nat) : priceAt n i k 2 = k 2 := by
  induction n generalizing i with
  | zero => rfl
  | succ n t => cases i <;> simp [priceAt,fee,cost,side,t]

variable {R : Word → Word → Prop} {p q : Word} {n i : Nat}

theorem overlapAt (h : Window R n p q) (m : i < n) :
    readAt n (i+1) p = readAt n i q := by
  induction n generalizing i p q with
  | zero => omega
  | succ n t =>
    change Extend (Window R n) p q at h
    cases i with
    | zero => simp only [readAt,h.2.2]
    | succ i =>
      simp only [readAt,h.2.2]
      exact t h.2.1 (by omega)

def column (n : Nat) (z : Entry) : Nat → Word
  | 0 => readAt n 0 (lower z.1)
  | i+1 => if i ≤ n then readAt n i (upper z.1) else readAt n n (upper z.2)

theorem triple {z : Entry} (h : Extend (Window R n) z.1 z.2) (m : i ≤ n) :
    column n z i = readAt n i (lower z.1) ∧
    column n z (i+1) = readAt n i (upper z.1) ∧
    column n z (i+2) = readAt n i (upper z.2) := by
  refine ⟨?_,by simp [column,m],?_⟩
  · cases i with
    | zero => rfl
    | succ i =>
      rw [overlapAt h.1 (show i < n by omega)]
      simp [column,show i ≤ n by omega]
  rcases Nat.eq_or_lt_of_le m with rfl|g
  · simp [column, Nat.not_succ_le_self]
  simp only [column,if_pos (show i+1 ≤ n by omega),h.2.2]
  exact overlapAt h.2.1 g

theorem adjacent (h : Window R n p q) (m : i ≤ n) :
    R (readAt n i p) (readAt n i q) := by
  induction n generalizing i p q with
  | zero => exact h
  | succ n t =>
    change Extend (Window R n) p q at h
    cases i with
    | zero =>
      simp only [readAt,← h.2.2]
      exact t h.1 (Nat.zero_le _)
    | succ i =>
      simp only [readAt,h.2.2]
      exact t h.2.1 (by omega)

theorem consecutive {z : Entry} (h : Extend (Window R n) z.1 z.2) (m : i ≤ n+1) :
    R (column n z i) (column n z (i+1)) := by
  by_cases g : i ≤ n
  · obtain ⟨a,b,_⟩ := triple h g
    rw [a,b]
    exact adjacent h.1 g
  have d : i = n+1 := by omega
  subst i
  obtain ⟨_,b,c⟩ := triple h (Nat.le_refl _)
  rw [b,c,h.2.2]
  exact adjacent h.2.1 (Nat.le_refl _)

def heightAt (n : Nat) (s : List Entry) (k : Price) (i : Nat) :=
  (s.map (fun z => cost k (column n z i))).sum

private theorem totalExcess {s : List Entry}
    (h : ∀ z ∈ s, Extend (Window R n) z.1 z.2) (m : i ≤ n) (k : Price) :
    sum excess s (priceAt n i k) =
      2*(heightAt n s k (i+1) : Int) - heightAt n s k i - heightAt n s k (i+2) := by
  induction s with
  | nil => simp [sum,heightAt]
  | cons z s t =>
    obtain ⟨a,b,c⟩ := triple (h z (List.mem_cons_self ..)) m
    have r := t (fun j l => h j (List.mem_cons_of_mem _ l))
    unfold sum heightAt at *
    simp only [excess] at r
    simp only [List.map_cons,List.sum_cons,a,b,c,readCost,excess]
    omega

theorem columns {x y u : L} (t : Test (Window R n) x y)
    (g : Match Eq u x) (h : Sync u.raw x.raw) :
    ∃ s : List Entry, (∀ z ∈ s, Admitted (Window R n) u y z) ∧
      (∀ z ∈ s, ∀ i ≤ n+1, R (column n z i) (column n z (i+1))) ∧
      ∀ k : Price, 1 ≤ k 2 → ∀ i ≤ n,
        heightAt n s k i + heightAt n s k (i+2) < 2 * heightAt n s k (i+1) := by
  obtain ⟨s,m,q⟩ := balance t g h
  refine ⟨s,m,fun z l i e => consecutive (m z l).2 e,?_⟩
  intro k p i v
  have d := q (priceAt n i k) (by rw [readTwo]; exact p)
  rw [totalExcess (R := R) (fun z l => (m z l).2) v] at d
  omega

end RangeH.Marks.Clock.TwoEvent.History.Grid
