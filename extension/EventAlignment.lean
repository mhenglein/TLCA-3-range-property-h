import extension.EventOrder

/- Align two projections by keeping all sufficiently high events.
   A gap in each coordinate lets us tolerate a bounded discrepancy. -/
namespace RangeH.Marks.Clock
open L

inductive Thin (n : Nat) : List Rank → List Rank → Prop where
  | nil : Thin n [] []
  | keep {r rs qs} : Thin n rs qs → Thin n (r::rs) (r::qs)
  | skip {r rs qs} : height r < n → Thin n rs qs → Thin n (r::rs) qs

variable {x y t u : L} {r p q : Rank} {d n k m : Nat} {rs ps qs : List Rank}

theorem Run.unique (h : Run x ps) (g : Run x qs) : ps = qs := by
  induction h generalizing qs with
  | stop h =>
    cases g with
    | stop => rfl
    | next k => exact (h.noPop k).elim
  | next p _ i =>
    cases g with
    | stop h => exact (h.noPop p).elim
    | next q j =>
      obtain ⟨rfl,rfl⟩ := p.unique q
      rw [i j]

theorem Flow.thin (h : Flow n x y) (a : Run x ps) (b : Run y qs) : Thin n ps qs := by
  induction a generalizing y qs with
  | stop d =>
    cases (Run.stop (d.flow h)).unique b
    exact .nil
  | next p _ i =>
    rcases h.project p with ⟨l,d⟩|⟨_,k,d,_⟩
    · exact .skip l (i d b)
    cases b with
    | stop s => exact (s.noPop k).elim
    | next q j =>
      obtain ⟨rfl,rfl⟩ := k.unique q
      exact .keep (i d j)

private theorem gap (v : Rank → Nat) (n d : Nat) (rs : List Rank) :
    ∃ k, n ≤ k ∧ k ≤ n + rs.length * d ∧ ∀ p ∈ rs, k ≤ v p → k+d ≤ v p := by
  by_cases g : ∀ p ∈ rs, n ≤ v p → n+d ≤ v p
  · exact ⟨n,Nat.le_refl _,by omega,g⟩
  have bad : ∃ p ∈ rs, n ≤ v p ∧ v p < n+d := by
    refine Classical.byContradiction (fun h => g ?_)
    exact fun p e l => Nat.le_of_not_gt (fun k => h ⟨p,e,l,k⟩)
  obtain ⟨p,e,_,h⟩ := bad
  obtain ⟨a,b,eq⟩ := List.append_of_mem e
  rw [eq]
  obtain ⟨k,l,r,t⟩ := gap v (n+d) d (a++b)
  refine ⟨k,by omega,?_,?_⟩
  · simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.succ_mul] at *
    omega
  intro x m s
  simp only [List.mem_append,List.mem_cons] at m
  rcases m with g|rfl|g
  · exact t _ (List.mem_append_left _ g) s
  · omega
  · exact t _ (List.mem_append_right _ g) s
termination_by rs.length
decreasing_by simp [eq]

private def counted (f : Rank → Bool) : List Rank → Nat
  | [] => 0
  | p::ps => (if f p then 1 else 0) + counted f ps

private theorem Thin.members (h : Thin n rs ps) (i : p ∈ ps) : p ∈ rs := by
  induction h with
  | nil => exact i
  | skip _ _ ih => exact List.mem_cons_of_mem _ (ih i)
  | keep _ ih =>
    simp only [List.mem_cons] at *
    exact i.imp_right ih

private theorem Thin.count (h : Thin n rs ps) {f : Rank → Bool}
    (low : ∀ p, height p < n → f p = false) : counted f ps = counted f rs := by
  induction h with
  | nil => rfl
  | skip l _ i => simp [counted,low _ l,i]
  | keep _ i => simp only [counted,i]

private theorem countEq {R : Rank → Rank → Prop} {f : Rank → Bool}
    (h : Rows R ps qs)
    (mono : ∀ p ∈ ps, ∀ q ∈ qs, R p q → f p = true → f q = true) :
    counted f ps ≤ counted f qs ∧ (counted f ps = counted f qs → ps.map f = qs.map f) := by
  induction h with
  | nil => simp [counted]
  | @cons p q ps qs e _ i =>
    have a := mono p (by simp) q (by simp) e
    obtain ⟨l,g⟩ := i (fun x d y s => mono x (by simp [d]) y (by simp [s]))
    simp only [counted,List.map,List.cons.injEq]
    cases u : f p <;> cases v : f q <;> simp [u,v] at a ⊢ <;> first | omega | exact ⟨l,g⟩

private theorem direction {R : Rank → Rank → Prop}
    (a : Thin n rs ps) (b : Thin n rs qs) (h : Rows R ps qs)
    (v : Rank → Nat) (le : ∀ p, v p ≤ height p)
    (slope : ∀ p q, R p q → v p ≤ v q + d) :
    ∃ k, n ≤ k ∧ k ≤ n + rs.length * d ∧
      ps.map (fun p => decide (k ≤ v p)) = qs.map (fun p => decide (k ≤ v p)) := by
  obtain ⟨k,l,m,g⟩ := gap v n d rs
  let f := fun p => decide (k ≤ v p)
  have e : ∀ p, height p < n → f p = false := by
    intro p i
    have j := le p
    simp [f]; omega
  refine ⟨k,l,m,(countEq (f := f) h ?_).2 ((a.count e).trans (b.count e).symm)⟩
  intro p i q _ h t
  simp only [f,decide_eq_true_eq] at t ⊢
  have := g p (a.members i) t
  have := slope p q h
  omega

private theorem combine {f g : Rank → Bool} (a : ps.map f = qs.map f)
    (b : ps.map g = qs.map g) :
    ps.map (fun p => f p || g p) = qs.map (fun p => f p || g p) := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp_all
  | cons p ps ih =>
    cases qs with
    | nil => cases a
    | cons q qs =>
      simp only [List.map,List.cons.injEq] at a b ⊢
      exact ⟨by rw [a.1,b.1],ih a.2 b.2⟩

/-- Skipping only low events preserves their complementary count.
    In each coordinate this turns a one-sided implication into agreement
    at every position of the projected lists. -/
theorem aligned (a : Thin n rs ps) (b : Thin n rs qs) (h : Rows (Skew d) ps qs) :
    ∃ f : Rank → Bool, ps.map f = qs.map f ∧
      (∀ p, height p < n → f p = false) ∧
      ∀ p, f p = false → height p < 2 * (n + rs.length * d) + 1 := by
  obtain ⟨i,l,m,k⟩ := direction a b h Rank.l (by intro p; unfold height; omega)
    (fun _ _ e => e.1)
  have rev : Rows (fun p q => Skew d q p) qs ps := by
    clear a b k m
    induction h with
    | nil => exact .nil
    | cons e _ ih => exact .cons e ih
  obtain ⟨j,t,u,w⟩ := direction b a rev Rank.r (by intro p; unfold height; omega)
    (fun _ _ e => e.2)
  refine ⟨_,combine k w.symm,?_,?_⟩
  · intro p h; simp [height] at h ⊢; omega
  intro p h; simp [height] at h ⊢; omega

def before (f : Rank → Bool) : List Rank → Nat
  | [] => 0
  | r::rs => if f r then 0 else before f rs + 1

theorem sameBefore {f : Rank → Bool} (e : ps.map f = qs.map f) :
    before f ps = before f qs := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp_all
  | cons p ps ih =>
    cases qs with
    | nil => cases e
    | cons q qs =>
      simp only [List.map,List.cons.injEq] at e
      simp only [before,e.1,ih e.2]

/-- Prefix of exactly k outer contractions, each below the rank cap. -/
inductive Prefix (m : Nat) : Nat → L → L → Prop where
  | nil (t : L) : Prefix m 0 t t
  | next {t u v : L} {r : Rank} {j} : Pop t r u → height r < m → Prefix m j u v →
      Prefix m (j+1) t v

theorem Prefix.red (h : Prefix m k x y) : Red x.raw y.raw := by
  induction h with
  | nil => exact .refl _
  | next h _ _ i => exact h.red.trans i

theorem Prefix.path (h : Prefix m k x y) : x = y ∨ Relation.TransGen (Move m) y x := by
  induction h with
  | nil => exact .inl rfl
  | next h l _ ih =>
    rcases ih with rfl|i
    · exact .inr (h.path l)
    exact .inr (i.trans (h.path l))

theorem Prefix.link {R} (s : Stable R) (h : Link R x y) (a : Sol x.raw)
    (l : Prefix m k x t) (r : Prefix m k y u) : Link R t u := by
  induction l generalizing y with
  | nil => cases r; exact h
  | next p _ _ ih =>
    obtain ⟨_,_,g,_,e⟩ := Link.pop s h a p
    cases r with | next i _ j =>
    obtain ⟨rfl,rfl⟩ := g.unique i
    exact ih e (a.fwd p.red) j

def Split (n : Nat) (t u : L) := Flow n t u ∧ ∀ ⦃p f a⦄, t = ap p f a →
    ∃ g b, u = ap p g b ∧ Flow n f g ∧ Flow n a b

theorem Flow.splitStop (h : Flow n x y) (e : Stop x) : Split n x y := by
  refine ⟨h,?_⟩
  rintro _ _ _ rfl
  cases e with | app s => exact h.spine s

theorem Flow.cut (h : Flow n x y) (a : Run x ps) (b : Run y qs)
    {f : Rank → Bool} (small : ∀ p, height p < n → f p = false)
    (cap : ∀ p, f p = false → height p < m) :
    ∃ t u, Prefix m (before f ps) x t ∧ Prefix m (before f qs) y u ∧ Split n t u := by
  induction a generalizing y qs with
  | stop s =>
    cases (Run.stop (s.flow h)).unique b
    exact ⟨_,_,.nil _,.nil _,h.splitStop s⟩
  | @next x v r rs p _ i =>
    rcases h.project p with ⟨l,d⟩|⟨_,k,d,g⟩
    · obtain ⟨_,_,u,w,e⟩ := i d b
      rw [before,small _ l]
      exact ⟨_,_,.next p (cap _ (small _ l)) u,w,e⟩
    cases b with
    | stop s => exact (s.noPop k).elim
    | next q j =>
      obtain ⟨_,rfl⟩ := k.unique q
      have eq := (k.unique q).1
      cases eq
      simp only [before]
      cases l : f r with
      | true => exact ⟨_,_,.nil _,.nil _,h,g⟩
      | false =>
        obtain ⟨_,_,u,w,e⟩ := i d j
        exact ⟨_,_,.next p (cap _ l) u,.next k (cap _ l) w,e⟩

end RangeH.Marks.Clock
