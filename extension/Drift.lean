import extension.Shifts

/- If no allowed prefix lets us descend to a child, the two
   projections must disagree on the selected high event.
   Follow that disagreement in the appropriate coordinate. -/
namespace RangeH.Marks.Clock
open L Frontier
namespace Events

variable {m n d k i l : Nat} {x y a b : L} {rs ps qs : List Rank} {f g : Nat → Nat}

theorem ends (p : Rows R ps qs) : ps.length = qs.length := by
  induction p with
  | nil => rfl
  | cons _ _ i => rw [List.length_cons,List.length_cons,i]

theorem finish {x a : L} {rs ps : List Rank} (h : Run x rs) (p : Flow n x a)
    (e : Run a ps) : Split n (state x rs.length) (state a ps.length) := by
  induction h generalizing a ps with
  | stop t =>
    cases (Run.stop (t.flow p)).unique e
    exact p.splitStop t
  | next j _ ih =>
    rw [List.length_cons,after j]
    rcases p.project j with ⟨_,l⟩|⟨_,f,g,_⟩
    · exact ih l e
    cases e with
    | stop h => exact (h.noPop f).elim
    | next k e =>
      cases (f.unique k).2
      rw [List.length_cons,after f]
      exact ih g e

def NoCut (n d count : Nat) (x y a b : L) (can : Nat → Prop) :=
  ∀ i j, j ≤ count → can i →
    Split n (state x i) (state a j) → Split n (state y i) (state b j) →
    Link (Skew d) (state b j) (state a j) → False

/-- Either reach the end, or reach an event with a large rank and the
    required property. -/
def Choice (m count : Nat) (x : L) (can pick : Nat → Prop) := can count ∨
  ∃ i, i < count ∧ m ≤ height (score x i) ∧ can i ∧ pick i

theorem first {can pick} (l : Link Eq x y) (s : Sol x.raw) (h : Run x rs) (p : Flow n x a)
    (q : Flow n y b) (r : Link (Skew d) b a) (hb : Run b ps)
    (w : NoCut n d ps.length x y a b can) (avail : Choice m rs.length x can pick) :
    ∃ i, i < rs.length ∧ m ≤ height (score x i) ∧ can i ∧ pick i := by
  rcases avail with g|u
  · obtain ⟨i,ha,rows⟩ := r.run (skewStable d) ((l.raw.sol s).fwd q.raw) hb
    have z := (compare (skewStable d) r ((l.raw.sol s).fwd q.raw) hb (Nat.le_refl _)).1
    rw [ends rows] at z
    have j' := finish (l.equalRun s h) q hb
    rw [ends rows] at j'
    exact (w rs.length i.length (Nat.le_of_eq (ends rows).symm) g (finish h p ha) j' z).elim
  exact u

theorem drift {l' : Nat} (l : Link Eq x y) (s : Sol x.raw) (h : Run x rs)
    (i : Kept n rs.length m x a f) (j : Kept n rs.length m y b g)
    (r : ∀ t, t < m → Skew d (score b t) (score a t))
    (e : l' < rs.length) (big : 2*(n+k*d)+1 ≤ height (score x l'))
    (neq : ∀ t, t < m → f t = l' → g t = l' → False) :
    ∃ p, Chain g f m k p ∧ (p 0 = l' ∨ p k = l') := by
  have eq (t) (v : t < rs.length) : score x t = score y t :=
    (compare stableEq l s h (Nat.le_of_lt v)).2 v
  have w (t) (v : t < m) : Skew d (score x (g t)) (score x (f t)) := by
    rw [eq _ (j.bound _ v),j.rank _ v,i.rank _ v]
    exact r _ v
  unfold height at big
  by_cases b : n+k*d ≤ (score x l').l
  · obtain ⟨t,lt,u⟩ := j.all l' e (by rw [← eq _ e]; unfold height; omega)
    have next : ∀ a, a < m → n ≤ (score x (f a)).l → ∃ z, z < m ∧ g z = f a := by
      intro a p e
      apply j.all _ (i.bound a p)
      rw [← eq _ (i.bound a p)]
      unfold height
      omega
    obtain ⟨v,z,e⟩ := traceEither (n := n) (k := k) (c := fun a => (score x a).l)
      j.mono i.mono next (fun a p => (w _ p).1) lt
      (fun h => neq t lt (h.symm.trans u) u) (by rwa [u])
    exact ⟨_,z,.inl (e.trans u)⟩
  obtain ⟨t,lt,u⟩ := i.all l' e (by unfold height; omega)
  have a : n+k*d ≤ (score x (f t)).r := by rw [u]; omega
  obtain ⟨v,z,e⟩ := traceEither (n := n) (c := fun a => (score x a).r) i.mono j.mono
    (fun b p e => i.all _ (j.bound _ p) (by unfold height; omega))
    (fun b p => (w _ p).2) lt (fun h => neq t lt u (h.symm.trans u)) a
  exact ⟨_,z.reverse,.inr (by simpa only [Nat.sub_self] using e.trans u)⟩

end Events

end RangeH.Marks.Clock
