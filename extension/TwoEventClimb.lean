import extension.TwoEventRatio

/- Pick successively larger histories in the actual order of
   the run, then successively smaller ones. Every interval
   [d K^j, d K^(j+1)) occurs on both sides of the peak. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index
open Frontier

def size (rs : List Word) (i : Nat) := (item rs i).length

def levels : Nat → Nat → Nat → Nat
  | d, _, 0 => d
  | d, K, n+1 => levels (K*d) K n

def Ladder (rs : List Word) (up : Bool) (n : Nat) (f g : Nat → Nat) (K : Nat) :
    Nat → Nat → Nat → Nat → Prop
  | _, 0, i, j => Order up i j ∧ Walk up n f g i j
  | d, k+1, i, j => ∃ l, Order up i l ∧ Walk up n f g i l ∧ d ≤ size rs l ∧
      size rs l < K*d ∧ Ladder rs up n f g K (K*d) k l j

variable {rs ps qs P Q : List Word} {i j n K d k : Nat} {up : Bool} {f g : Nat → Nat}
  {x y a b : L}

theorem levels.high (h : 1 ≤ K) (k) : d ≤ levels d K k := by
  induction k generalizing d with
  | zero => exact Nat.le_refl _
  | succ k q =>
    have := Nat.mul_le_mul_right d h
    rw [levels]
    exact Nat.le_trans (by simpa using this) (q (d := K*d))

private theorem positive (h : 1 ≤ K) {i j : Nat} (e : i < j) : K*i < K*j :=
  Nat.mul_lt_mul_of_pos_left e h

private theorem step (h : 1 ≤ K) (t : Walk up n f g i j)
    (e : ∀ u v, Arrow n f g u v → size rs v ≤ K * size rs u)
    (a : size rs i < d) (b : d ≤ size rs j) :
    ∃ l, Order up i l ∧ Walk up n f g i l ∧ d ≤ size rs l ∧ size rs l < K*d ∧
      Walk up n f g l j := by
  induction t with
  | nil => omega
  | @cons i v j m w t q =>
    by_cases p : d ≤ size rs v
    · exact ⟨v,m,.cons m w (.nil _),p,Nat.lt_of_le_of_lt (e _ _ w) (positive h a),t⟩
    obtain ⟨l,u,k,x,y,z⟩ := q (Nat.lt_of_not_ge p) b
    exact ⟨l,by cases up <;> simp [Order] at * <;> omega,.cons m w k,x,y,z⟩

theorem climb (h : 1 ≤ K) (t : Walk up n f g i j)
    (e : ∀ u v, Arrow n f g u v → size rs v ≤ K * size rs u)
    (a : size rs i < d) (b : levels d K k ≤ size rs j) :
    Ladder rs up n f g K d k i j := by
  induction k generalizing i d with
  | zero =>
    rw [levels] at b
    exact ⟨t.ordered.resolve_left (by rintro rfl; omega),t⟩
  | succ k q =>
    have l := Nat.le_trans (levels.high h (k+1)) b
    obtain ⟨u,p,w,x,y,z⟩ := step h t e a l
    exact ⟨u,p,w,x,y,q z y b⟩

theorem pairSize (r : Pairs (Ratio K) ps qs)
    (l : Record Q y b rs ps f) (s : Record P x a rs qs g)
    (e : Arrow ps.length f g i j) : Ratio K (item rs i) (item rs j) := by
  obtain ⟨z,w,rfl,rfl⟩ := e
  rw [← l.same w,← s.same (by rwa [← lengths r])]
  exact pairAt r w

def Mountain (P Q : List Word) (K d k : Nat) (x y a b : L) :=
  ∃ rs ps qs f g i, Tape x rs ∧ Tape y rs ∧ Tape b ps ∧ Tape a qs ∧
    Pairs (Ratio K) ps qs ∧ Record Q y b rs ps f ∧ Record P x a rs qs g ∧
    Displaced (levels d K k) rs ps.length f g i ∧
    ∃ up u w, u < rs.length ∧ w < rs.length ∧
      (∀ j, j < qs.length → g j ≠ u) ∧ (∀ j, j < ps.length → f j ≠ w) ∧
      item rs u ∈ P ∧ item rs w ∈ Q ∧
      Ladder rs up ps.length f g K d k u i ∧ Ladder rs (!up) ps.length g f K d k w i

theorem mountains (h : 1 ≤ K) (s : ∀ v ∈ P, v.length < d) (t : ∀ v ∈ Q, v.length < d)
    (v : Traversal P Q (Ratio K) (levels d K k) x y a b) : Mountain P Q K d k x y a b := by
  obtain ⟨rs,ps,qs,f,g,i,l,r,m,n,e,a',b',z,up,u,w,o,p,q,j,x',y',_,_,i',j'⟩ := v
  have high : levels d K k ≤ size rs i :=
    Nat.le_trans z.2.1 (List.count_le_length ..)
  refine ⟨_,_,_,_,_,_,l,r,m,n,e,a',b',z,up,u,w,o,p,q,j,x',y',?_,?_⟩
  · exact climb h i' (fun _ _ k => (pairSize e a' b' k).2) (s _ x') high
  exact climb h j'.rev (fun _ _ k => by
    obtain ⟨_,v,w,t⟩ := k
    exact (pairSize e a' b' ⟨_,v,t,w⟩).1) (t _ y') high

end RangeH.Marks.Clock.TwoEvent.History.Index
