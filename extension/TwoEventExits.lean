import extension.TwoEventPeak

/- A walk from a large word to a small one has to leave a
   directed cycle. Include stopping as an alternative to an edge.
   This applies twice, starting at the SAME firing. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index.Origin

abbrev Graph := Nat → Nat → Prop

inductive Reach (E : Graph) : Nat → Nat → Prop where
  | nil (i) : Reach E i i
  | cons {i j k} : E i j → Reach E j k → Reach E i k

/-- From s we reach i, with an edge to j on a cycle through i.
    There is a choice at i, either stop or leave by another edge. -/
def Exit (E : Graph) (s t : Nat) :=
  ∃ i j, Reach E s i ∧ E i j ∧ Reach E j i ∧
    (i = t ∨ ∃ k, E i k ∧ j ≠ k ∧ Reach E k t)

variable {E : Graph} {i j k r s t : Nat} {xs : List Nat}

inductive Simple (E : Graph) : Nat → Nat → List Nat → Prop where
  | nil (i : Nat) : Simple E i i [i]
  | cons {i j k : Nat} {xs : List Nat} : E i j → i ∉ xs → Simple E j k xs → Simple E i k (i::xs)

theorem Simple.nodup (p : Simple E s t xs) : xs.Nodup := by
  induction p with
  | nil => simp
  | cons _ e _ l => exact List.nodup_cons.mpr ⟨e,l⟩

private theorem starts (p : Simple E s t xs) : s ∈ xs := by cases p <;> simp

private theorem ends (p : Simple E s t xs) : Reach E s t := by
  induction p with
  | nil => exact .nil _
  | cons e _ _ i => exact .cons e i

private theorem atNode (p : Simple E s t xs) (h : i ∈ xs) :
    Reach E s i ∧ (i = t ∨ ∃ k, E i k ∧ k ∈ xs ∧ s ≠ k ∧ Reach E k t) := by
  induction p with
  | nil =>
    simp only [List.mem_singleton] at h
    exact ⟨h.symm ▸ Reach.nil _,.inl h⟩
  | cons e d w a =>
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨.nil _,.inr ⟨_,e,List.mem_cons_of_mem _ (starts w),
        fun r => d (r.symm ▸ starts w),ends w⟩⟩
    obtain ⟨p,rfl|⟨u,f,b,_,g⟩⟩ := a m
    · exact ⟨.cons e p,.inl rfl⟩
    exact ⟨.cons e p,.inr ⟨_,f,List.mem_cons_of_mem _ b,fun r => d (r.symm ▸ b),g⟩⟩

private theorem extend (e : E i j) (a : Simple E j t xs) :
    Exit E i t ∨ Simple E i t (i::xs) := by
  by_cases r : i ∈ xs
  · obtain ⟨w,h⟩ := atNode a r
    refine .inl ⟨_,_,.nil _,e,w,?_⟩
    rcases h with z|⟨_,f,_,n,g⟩
    · exact .inl z
    exact .inr ⟨_,f,n,g⟩
  exact .inr (.cons e r a)

def flip (E : Graph) : Graph := fun i j => E j i
def turn (R : Word → Word → Prop) := fun p q => R q p

variable {R : Word → Word → Prop} {p q : Word} {K d : Nat} {key : Word → Nat}

theorem reverse (l : Path R p q) : Path (turn R) q p := by
  induction l with
  | refl => exact .refl
  | head e _ a => exact a.tail e

private theorem simple (l : Path R p q) (shape : ∀ ⦃x y⦄, R x y → E (key x) (key y))
    (cost : ∀ ⦃x y⦄, R x y → x.length ≤ K*y.length)
    (pos : 1 ≤ K) (small : q.length < d) :
    Exit E (key p) (key q) ∨
    ∃ xs, Simple E (key p) (key q) xs ∧ p.length < K^xs.length * d := by
  induction l with
  | refl =>
    exact .inr ⟨_,.nil _,by simpa using Nat.lt_of_lt_of_le small (show d ≤ K*d by simpa using Nat.mul_le_mul_right d pos)⟩
  | @head a b c e _ z =>
    rcases z small with ⟨i,j,u,f,v,h⟩|⟨ys,t,s⟩
    · exact .inl ⟨_,_,.cons (shape e) u,f,v,h⟩
    rcases extend (shape e) t with h|h
    · exact .inl h
    refine .inr ⟨_,h,?_⟩
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm (K^ys.length),Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (cost e) (Nat.mul_lt_mul_of_pos_left s pos)

private theorem contained {vs : List Nat} (a : Simple E i j xs)
    (h : ∀ ⦃l r⦄, E l r → l ∈ vs) (m : j ∈ vs) : xs ⊆ vs := by
  induction a with
  | nil => simpa
  | cons e _ _ l => exact List.cons_subset.mpr ⟨h e,l m⟩

theorem exit {vs : List Nat} (l : Path R p q)
    (shape : ∀ ⦃x y⦄, R x y → E (key x) (key y))
    (cost : ∀ ⦃x y⦄, R x y → x.length ≤ K*y.length) (pos : 1 ≤ K)
    (nodes : ∀ ⦃l r⦄, E l r → l ∈ vs) (last : key q ∈ vs)
    (small : q.length < d) (large : K^vs.length*d ≤ p.length) :
    Exit E (key p) (key q) := by
  rcases simple l shape cost pos small with e|⟨_,a,b⟩
  · exact e
  have u := a.nodup.length_le_of_subset (contained a nodes last)
  exact False.elim (Nat.not_lt_of_ge (Nat.le_trans
    (Nat.mul_le_mul_right d (Nat.pow_le_pow_right pos u)) large) b)

end RangeH.Marks.Clock.TwoEvent.History.Index.Origin
