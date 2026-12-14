import extension.ForwardTransfer

/- Allow extra root events before or after a bounded reduction on
   one arm. After any retained event the usual coverage resumes. -/
namespace RangeH.Marks.Clock
open L Frontier

namespace Events

inductive Segment : L → L → Prop where
  | nil (x) : Segment x x
  | step {x y z : L} {r : Rank} : Pop x r y → Segment y z → Segment x z

def Route (n : Nat) (x y : L) :=
  ∃ t u, Segment x t ∧ Flow n t u ∧ Segment u y

structure Window (n k m : Nat) (x y : L) (f : Nat → Nat) : Prop where
  chart : Chart n k m x y f
  left : ∀ j i, j < m → f j ≤ i → i < k → n ≤ height (score x i) →
    ∃ l, l < m ∧ f l = i

def Full (n k m : Nat) (x : L) (f : Nat → Nat) :=
  ∀ i, i < k → n ≤ height (score x i) → ∃ j, j < m ∧ f j = i

variable {n m i j k : Nat} {x y z t u a b : L} {p r : Rank} {rs ps : List Rank}
  {f : Nat → Nat} {R : Rank → Rank → Prop}

theorem Segment.red (h : Segment x y) : Red x.raw y.raw := by
  induction h with
  | nil => exact .refl _
  | step p _ i => exact p.red.trans i

theorem Segment.trans (h : Segment x y) (g : Segment y z) : Segment x z := by
  induction h with
  | nil => exact g
  | step p _ i => exact .step p (i g)

theorem Segment.forward (k : Segment x z) (r : Stable R) (l : Link R x y)
    (s : Sol x.raw) :
    ∃ t i, Segment y t ∧ Link R z t ∧ Turns i x.raw z.raw ∧ Turns i y.raw t.raw := by
  induction k generalizing y with
  | nil => exact ⟨_,_,.nil _,l,.nil _,.nil _⟩
  | step p _ ih =>
    obtain ⟨_,_,q,_,d⟩ := Link.pop r l s p
    obtain ⟨_,_,a,b,i,j⟩ := ih d (s.fwd p.red)
    exact ⟨_,_,.step q a,b,.next p.turn i,.next q.turn j⟩

theorem Segment.backward (k : Segment y t) (r : Stable R) (l : Link R x y)
    (s : Sol x.raw) :
    ∃ z i, Segment x z ∧ Link R z t ∧ Turns i x.raw z.raw ∧ Turns i y.raw t.raw := by
  induction k generalizing x with
  | nil => exact ⟨_,_,.nil _,l,.nil _,.nil _⟩
  | step q _ ih =>
    obtain ⟨_,h⟩ := runExists s
    cases h with
    | stop h => exact (Link.stop r l s h |>.noPop q).elim
    | next p _ =>
      obtain ⟨_,_,q',_,d⟩ := Link.pop r l s p
      cases (q.unique q').2
      obtain ⟨_,_,a,b,i,j⟩ := ih d (s.fwd p.red)
      exact ⟨_,_,.step p a,b,.next p.turn i,.next q.turn j⟩

theorem Segment.project (k : Segment x y) (p : Flow n x z) :
    ∃ t, Segment z t ∧ Flow n y t := by
  induction k generalizing z with
  | nil => exact ⟨_,.nil _,p⟩
  | step e _ ih =>
    rcases p.project e with ⟨_,q⟩|⟨_,h,q,_⟩
    · exact ih q
    obtain ⟨_,w,b⟩ := ih q
    exact ⟨_,.step h w,b⟩

theorem Route.red (h : Route n x y) : Red x.raw y.raw := by
  obtain ⟨_,_,a,p,b⟩ := h
  exact a.red.trans (p.raw.trans b.red)

theorem simple (p : Flow n x y) : Route n x y := ⟨_,_,.nil _,p,.nil _⟩

theorem fullWindow (u : Kept n k m x y f) : Window n k m x y f :=
  ⟨u.chart,fun _ _ _ _ => u.all _⟩

theorem Window.source (w : Window n k m x y f) (p : Pop t r x) :
    Window n (k+1) m t y (fun i => f i + 1) := by
  have h := w.chart
  refine ⟨⟨fun i a => Nat.succ_lt_succ (h.bound _ a),
    fun _ _ l a => Nat.succ_lt_succ (h.mono _ _ l a),?_,?_⟩,?_⟩
  · intro i a; rw [later p,h.rank _ a]
  · intro i a; rw [after p]; exact h.split _ a
  intro j i a l b t
  cases i with
  | zero => cases l
  | succ i =>
    rw [later p] at t
    obtain ⟨u,m,rfl⟩ := w.left _ _ a (Nat.le_of_succ_le_succ l) (Nat.lt_of_succ_lt_succ b) t
    exact ⟨_,m,rfl⟩

theorem Window.target (w : Window n k (m+1) x y f) (p : Pop y r t) :
    Window n k m x t (fun i => f (i+1)) := by
  have h := w.chart
  refine ⟨⟨fun i a => h.bound _ (Nat.succ_lt_succ a),
    fun _ _ l a => h.mono _ _ (Nat.succ_lt_succ l) (Nat.succ_lt_succ a),?_,?_⟩,?_⟩
  · intro i a; rw [h.rank _ (Nat.succ_lt_succ a),later p]
  · intro i a; rw [← after p]; exact h.split _ (Nat.succ_lt_succ a)
  intro j i a l b t
  obtain ⟨u,v,rfl⟩ := w.left _ _ (Nat.succ_lt_succ a) l b t
  cases u with
  | zero =>
    have := h.mono 0 _ (Nat.zero_lt_succ _) (Nat.succ_lt_succ a)
    exact (Nat.not_le_of_lt this l).elim
  | succ => exact ⟨_,Nat.lt_of_succ_lt_succ v,rfl⟩


theorem Segment.source (e : Segment x t) (u : Run x rs)
    (w : ∀ {qs}, Run t qs → ∃ g, Window n qs.length ps.length t y g ∧
      Split n (state t qs.length) (state y ps.length)) :
    ∃ g, Window n rs.length ps.length x y g ∧ Split n (state x rs.length) (state y ps.length) := by
  induction e generalizing rs with
  | nil => exact w u
  | step p _ ih =>
    cases u with
    | stop h => exact (h.noPop p).elim
    | next q u =>
      cases (p.unique q).2
      obtain ⟨_,g,s⟩ := ih u w
      rw [List.length_cons,after p]
      exact ⟨_,g.source p,s⟩

theorem Segment.target (e : Segment t y) (v : Run y ps)
    (w : ∀ {qs}, Run t qs → ∃ g, Window n k qs.length x t g ∧
      Split n (state x k) (state t qs.length)) :
    ∃ g, Window n k ps.length x y g ∧ Split n (state x k) (state y ps.length) := by
  induction e with
  | nil => exact w v
  | step j _ ih =>
    apply ih v
    intro qs h
    obtain ⟨_,g,s⟩ := w (.next j h)
    rw [List.length_cons,after j] at s
    exact ⟨_,g.target j,s⟩

theorem Route.window (e : Route n x y) (u : Run x rs) (v : Run y ps) :
    ∃ g, Window n rs.length ps.length x y g ∧ Split n (state x rs.length) (state y ps.length) := by
  obtain ⟨_,_,a,p,b⟩ := e
  apply a.source u
  intro qs h
  apply b.target v
  intro _ w
  obtain ⟨_,g⟩ := projection p h w
  exact ⟨_,fullWindow g,finish h p w⟩

end Events

end RangeH.Marks.Clock
