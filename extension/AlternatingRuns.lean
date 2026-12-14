import extension.Drift

/- In a strict example one would see two long subsequences of
   complete runs in which both the operators and the arguments
   form chains. Componentwise comparison is stronger than comparing
   the two applications after contracting them. -/
namespace RangeH.Marks.Clock
open L Frontier Events

def Parts (x y : Tm) := ∃ f a g b,
  x = Tm.ap f a ∧ y = Tm.ap g b ∧ Below f g ∧ Below a b

variable {a b u v x y z : Tm} {i j k l : Nat} {p : Nat → Nat} {s t : Nat → Tm}

theorem Parts.apps {f g : Tm} : Parts (Tm.ap f a) (Tm.ap g b) ↔ Below f g ∧ Below a b := by
  constructor
  · rintro ⟨_,_,_,_,h,w,d⟩
    cases h
    cases w
    exact d
  exact fun h => ⟨_,_,_,_,rfl,rfl,h⟩

theorem Parts.trans (h : Parts x y) (w : Parts y z) : Parts x z := by
  obtain ⟨_,_,_,_,rfl,rfl,p,q⟩ := h
  obtain ⟨_,_,_,_,e,rfl,k,l⟩ := w
  cases e
  exact ⟨_,_,_,_,rfl,rfl,p.trans k,q.trans l⟩

theorem Parts.structural (e : Approx x y) (a : Sol x) {z} (i : Turn x z) : Parts x y := by
  have form : ∃ f t, x = Tm.ap f t := by cases i <;> exact ⟨_,_,rfl⟩
  obtain ⟨_,_,rfl⟩ := form
  cases e with
  | erase e => exact (e a).elim
  | app g h =>
    exact apps.mpr ⟨Directed.below ⟨_,_,.refl _,.refl _,g⟩,
      Directed.below ⟨_,_,.refl _,.refl _,h⟩⟩

/-- Read the same positions in two runs. The positions are strictly
    increasing or strictly decreasing. Comparisons always go from
    s i to t i, then componentwise from t i to s (i+1). -/
structure Sequence (k : Nat) (x y : Tm) (p : Nat → Nat) (s t : Nat → Tm) : Prop where
  order : ∃ side, ∀ i j, i < j → j ≤ k → Along side (p i) (p j)
  positions : ∀ i, i ≤ k → Turns (p i) x (s i) ∧ Turns (p i) y (t i) ∧
    (∃ u, Turn (s i) u) ∧ (∃ v, Turn (t i) v)
  shape : ∀ i, i ≤ k → Approx (s i) (t i)
  across : ∀ i, i < k → Parts (t i) (s (i+1))

private theorem partsAt {n d} {x y a b : L} (i : Split n x a) (j : Split n y b)
    (l : Link (Skew d) b a) (s : Sol y.raw) {r u} (p : Pop y r u) {v w} (z : Pop x v w) : Parts y.raw x.raw := by
  obtain ⟨_,_,_,rfl⟩ := p.source
  obtain ⟨_,_,rfl,h,k⟩ := j.2 rfl
  have t := s.fwd j.1.raw
  cases l with
  | erase d => exact (d t).elim
  | app _ e w =>
    obtain ⟨_,_,_,rfl⟩ := z.source
    obtain ⟨_,_,eq,d,m⟩ := i.2 rfl
    cases eq
    exact Parts.apps.mpr ⟨Directed.below ⟨_,_,h.raw,d.raw,e.raw⟩,
      Directed.below ⟨_,_,k.raw,m.raw,w.raw⟩⟩

namespace Events
variable {x y a b : L} {m n d : Nat} {rs ps qs : List Rank} {f g : Nat → Nat}

theorem reached (r : Run x rs) (h : i ≤ rs.length) : Turns i x.raw (state x i).raw := by
  induction i generalizing x rs with
  | zero => exact .nil _
  | succ i ih =>
    cases r with
    | stop => cases h
    | next j r =>
      rw [after j]
      exact .next j.turn (ih r (Nat.le_of_succ_le_succ h))

theorem available (r : Run x rs) (h : i < rs.length) : ∃ z, Turn (state x i).raw z := by
  obtain ⟨_,p⟩ := get r h
  exact ⟨_,p.turn⟩

/-- The retained positions alone suffice to read off an ordered
    selection. Coverage of high events is a separate condition. -/
structure Chart (n k m : Nat) (x y : L) (f : Nat → Nat) : Prop where
  bound : ∀ i, i < m → f i < k
  mono : ∀ i j, i < j → j < m → f i < f j
  rank : ∀ i, i < m → score x (f i) = score y i
  split : ∀ i, i < m → Split n (state x (f i)) (state y i)

theorem Kept.chart (h : Kept n l m x y f) : Chart n l m x y f :=
  ⟨h.bound,h.mono,h.rank,h.split⟩

theorem Chain.traceBounds (u : ∀ i, i < m → f i < l) (v : ∀ i, i < m → g i < l)
    (e : Chain g f m (k+1) p) (w : i ≤ k+1) : p i < l := by
  rcases Nat.lt_or_eq_of_le w with h|rfl
  · obtain ⟨_,d,rfl',_⟩ := e.edge i h
    rw [← rfl']
    exact v _ d
  obtain ⟨_,d,_,r⟩ := e.edge k (Nat.lt_succ_self _)
  rw [← r]
  exact u _ d

theorem Chart.readOff (l : Link Eq x y) (s : Sol x.raw) (h : Run x rs)
    (u : Chart n rs.length ps.length x a f) (v : Chart n rs.length ps.length y b g)
    (r : Link (Skew d) b a) (t : Sol b.raw) (q : Run b ps) (e : Chain g f ps.length (k+1) p) :
    Sequence (k+1) x.raw y.raw p (fun i => (state x (p i)).raw) (fun i => (state y (p i)).raw) := by
  have o := l.equalRun s h
  have w (i) (d : i ≤ k+1) := Chain.traceBounds u.bound v.bound e d
  refine ⟨e.mono,?_,?_,?_⟩
  · intro i d
    have a := w i d
    exact ⟨reached h (Nat.le_of_lt a),reached o (Nat.le_of_lt a),available h a,available o a⟩
  · intro i d
    exact (compare stableEq l s h (Nat.le_of_lt (w i d))).1.raw
  intro i d
  obtain ⟨j,z,th,ak⟩ := e.edge i d
  have a := u.split _ z
  have b := v.split _ z
  rw [th] at b
  rw [ak] at a
  have a' := w i (Nat.le_of_lt d)
  obtain ⟨_,p'⟩ := get o a'
  obtain ⟨_,p''⟩ := get h (w (i+1) d)
  exact partsAt a b (compare (skewStable _) r t q (Nat.le_of_lt z)).1
    ((l.raw.sol s).fwd (located o (Nat.le_of_lt a'))) p' p''

theorem traceRange (u : Kept n l m x a f) (v : Kept n l m y b g)
    (e : Chain g f m (k+1) p) (w : i ≤ k+1) : p i < l :=
  Chain.traceBounds u.bound v.bound e w

theorem readOff (l : Link Eq x y) (s : Sol x.raw) (h : Run x rs)
    (u : Kept n rs.length ps.length x a f) (v : Kept n rs.length ps.length y b g)
    (r : Link (Skew d) b a) (t : Sol b.raw) (q : Run b ps) (e : Chain g f ps.length (k+1) p) :
    Sequence (k+1) x.raw y.raw p (fun i => (state x (p i)).raw) (fun i => (state y (p i)).raw) :=
  Chart.readOff l s h u.chart v.chart r t q e

theorem together {n d x y a b can pick} {rs ps : List Rank} (l : Link Eq x y)
    (a' : Sol x.raw) (c : Flow n x a) (u : Flow n y b) (r : Link (Skew d) b a)
    (e : Run x rs) (z : Run b ps) (k : Nat)
    (stop : NoCut n d ps.length x y a b can) (avail : Choice (2*(n+(k+1)*d)+1) rs.length x can pick) :
    ∃ p, Sequence (k+1) x.raw y.raw p (fun i => (state x (p i)).raw)
      (fun i => (state y (p i)).raw) ∧ ∃ i, i ≤ k+1 ∧ pick (p i) := by
  have t := (l.raw.sol a').fwd u.raw
  obtain ⟨_,g,o⟩ := r.run (skewStable d) t z
  obtain ⟨f,hf⟩ := projection c e g
  obtain ⟨q,hq⟩ := projection u (l.equalRun a' e) z
  rw [← ends o] at hf
  obtain ⟨m,h',big,pu,pv⟩ := first l a' e c u r z stop avail
  have link (s) (i : s < ps.length) := compare (skewStable d) r t z (Nat.le_of_lt i)
  have neq (s) (i : s < ps.length) (ef : f s = m) (eq : q s = m) : False := by
    have lf := hf.split s i
    have rq := hq.split s i
    rw [ef] at lf
    rw [eq] at rq
    exact stop _ _ (Nat.le_of_lt i) pu lf rq (link s i).1
  obtain ⟨p,hp,which⟩ := drift l a' e hf hq (fun s i => (link s i).2 i) h' big neq
  refine ⟨_,readOff l a' e hf hq r t z hp,?_⟩
  rcases which with w|w
  · exact ⟨0,Nat.zero_le _,w.symm ▸ pv⟩
  exact ⟨_,Nat.le_refl _,w.symm ▸ pv⟩

end Events

end RangeH.Marks.Clock
