import extension.Veil

/- The two projections may end with different substitutions.
   Compare ranks on the underlying runs. At each retained event
   reduce the substituted operator and argument separately. -/
namespace RangeH.Marks.Clock
open Frontier

/-- Each endpoint reduces without contracting its outer
    application. The middle call is a structural intermediate. -/
def Bridge (x z y : Tm) :=
  ∃ b a, Red x b ∧ Separate Red x b ∧ Red y a ∧ Separate Red y a ∧
    Approx b z ∧ Approx z a ∧ Parts x z ∧ Parts z y

/-- One choice of target positions works for every structural
    intermediate, in the same chronological order as the sources. -/
def Interleaved (k : Nat) (a b : Tm) (p : Nat → Nat) (s t : Nat → Tm) :=
  ∃ q : Nat → Nat, (∀ i j, i < k → j < k → (q i < q j ↔ p i < p j)) ∧
    ∀ i, i < k → q i ≤ p i ∧ q i ≤ p (i+1) ∧
      ∀ m, Approx b m → Approx m a → ∃ z, Turns (q i) m z ∧ (∃ u, Turn z u) ∧
        Bridge (t i) z (s (i+1))

namespace Events
open L Frontier

variable {i k n d : Nat} {x y a b : L} {rs ps qs : List Rank}
  {f g p : Nat → Nat} {σ τ : MapL}

private theorem originalScore (h : Veil σ) (r : Run a qs) (e : Rooted a.raw)
    (l : i < qs.length) : score (fill σ a) i = score a i := by
  obtain ⟨_,q⟩ := get r l
  rw [score,h.state r e (Nat.le_of_lt l),fired (q.substitute σ)]

theorem veiledShift (h : Link Eq x y) (s : Sol x.raw) (r : Run x rs)
    (u : Window n rs.length ps.length x (fill σ a) f)
    (z : Window n rs.length ps.length y (fill τ b) g)
    (cover : Full n rs.length ps.length x f ∨ Full n rs.length ps.length y g)
    (e : Link (Spread d) b a) (t : Sol b.raw)
    (v : Run b ps) (w : Run a qs) (len : ps.length = qs.length)
    (vs : Veil σ) (vt : Veil τ) (ra : Rooted a.raw) (rb : Rooted b.raw)
    (l : i < rs.length) (big : n + k*(d+d) ≤ height (score x i))
    (neq : ∀ j, j < ps.length → f j = i → g j = i → False) :
    ∃ p l, Chain g f ps.length k p ∧ Earliest k l p ∧ p l = i := by
  refine laterShift h s r u z cover ?_ l big neq
  intro j bnd
  rw [originalScore vt v rb bnd,originalScore vs w ra (Nat.lt_of_lt_of_eq bnd len)]
  exact (compare (spreadStable d) e t v (Nat.le_of_lt bnd)).2 bnd

private theorem originalParts {r : Rank} {t : L} (h : Veil σ) (p : Pop a r t)
    (u : Split n x (fill σ a)) : Parts x.raw a.raw ∧ Parts a.raw x.raw ∧ Red x.raw a.raw ∧ Separate Red x.raw a.raw := by
  obtain ⟨_,_,_,rfl⟩ := p.source
  cases x with
  | v => cases u.1.atVar
  | lam => obtain ⟨_,e,_⟩ := u.1.abs; cases e
  | ap =>
    obtain ⟨_,_,e,b,c⟩ := u.2 rfl
    cases e
    have f := (b.raw.trans h.red).eqH
    have g := (c.raw.trans h.red).eqH
    exact ⟨Parts.apps.mpr ⟨.eq f,.eq g⟩,Parts.apps.mpr ⟨.eq f.symm,.eq g.symm⟩,
      (b.raw.trans h.red).ap (c.raw.trans h.red),by
        intro _ _ r
        cases r
        exact ⟨_,_,rfl,b.raw.trans h.red,c.raw.trans h.red⟩⟩

theorem veiledReadOff (h : Link Eq x y) (s : Sol x.raw) (r : Run x rs)
    (u : Chart n rs.length ps.length x (fill σ a) f)
    (z : Chart n rs.length ps.length y (fill τ b) g)
    (e : Link (Spread d) b a) (t : Sol b.raw)
    (v : Run b ps) (w : Run a qs) (len : ps.length = qs.length)
    (vs : Veil σ) (vt : Veil τ) (ra : Rooted a.raw) (rb : Rooted b.raw)
    (chain : Chain g f ps.length k p) (hk : 0 < k) :
    Sequence k x.raw y.raw p (fun j => (state x (p j)).raw) (fun j => (state y (p j)).raw) := by
  have ry := h.equalRun s r
  have bound (j) (l : j ≤ k) : p j < rs.length := by
    cases k with
    | zero => omega
    | succ k => exact Chain.traceBounds u.bound z.bound chain l
  refine ⟨chain.mono,?_,?_,?_⟩
  · intro j l
    have a := bound j l
    exact ⟨reached r (Nat.le_of_lt a),reached ry (Nat.le_of_lt a),available r a,available ry a⟩
  · intro j l
    exact (compare stableEq h s r (Nat.le_of_lt (bound j l))).1.raw
  intro i l
  obtain ⟨j,bnd,gj,fj⟩ := chain.edge i l
  have bnd' := Nat.lt_of_lt_of_eq bnd len
  have a' := u.split j bnd
  have b' := z.split j bnd
  rw [fj,vs.state w ra (Nat.le_of_lt bnd')] at a'
  rw [gj,vt.state v rb (Nat.le_of_lt bnd)] at b'
  obtain ⟨_,pa⟩ := get w bnd'
  obtain ⟨_,pb⟩ := get v bnd
  have link := (compare (spreadStable d) e t v (Nat.le_of_lt bnd)).1.raw
  have mid := Parts.structural link (t.fwd (located v (Nat.le_of_lt bnd))) pb.turn
  exact (originalParts vt pb b').1.trans (mid.trans (originalParts vs pa a').2.1)

private theorem rankIndex {k m} (b : ∀ i j, i < j → j < m → f i < f j)
    (l : k < m) : k ≤ f k := by
  induction k with
  | zero => omega
  | succ k ih => exact Nat.lt_of_le_of_lt (ih (by omega)) (b _ _ (Nat.lt_succ_self _) l)

theorem veiledInterleave
    (u : Chart n rs.length ps.length x (fill σ a) f)
    (z : Chart n rs.length ps.length y (fill τ b) g)
    (t : Sol b.raw)
    (v : Run b ps) (w : Run a qs) (len : ps.length = qs.length)
    (vs : Veil σ) (vt : Veil τ) (ra : Rooted a.raw) (rb : Rooted b.raw)
    (chain : Chain g f ps.length k p) :
    Interleaved k a.raw b.raw p (fun j => (state x (p j)).raw) (fun j => (state y (p j)).raw) := by
  let q := fun i => if l : i < k then (chain.edge i l).choose else 0
  have atQ (i) (l : i < k) : q i < ps.length ∧ g (q i) = p i ∧ f (q i) = p (i+1) := by
    simp only [q,dif_pos l]
    exact (chain.edge i l).choose_spec
  refine ⟨q,?_,?_⟩
  · intro i j hi hj
    obtain ⟨a,ai,_⟩ := atQ i hi
    obtain ⟨b,aj,_⟩ := atQ j hj
    rw [← ai,← aj]
    constructor
    · exact fun l => z.mono _ _ l b
    intro d
    rcases Nat.lt_trichotomy (q i) (q j) with l|l|l
    · exact l
    · rw [l] at d
      exact (Nat.lt_irrefl _ d).elim
    exact (Nat.lt_asymm d (z.mono _ _ l a)).elim
  intro i l
  let j := q i
  obtain ⟨bnd,gj,fj⟩ := atQ i l
  refine ⟨gj ▸ rankIndex z.mono bnd,fj ▸ rankIndex u.mono bnd,?_⟩
  intro mid lo hi
  have bnd' := Nat.lt_of_lt_of_eq bnd len
  have a' := u.split j bnd
  have b' := z.split j bnd
  rw [fj,vs.state w ra (Nat.le_of_lt bnd')] at a'
  rw [gj,vt.state v rb (Nat.le_of_lt bnd)] at b'
  obtain ⟨_,pa⟩ := get w bnd'
  obtain ⟨_,pb⟩ := get v bnd
  have sb := t.fwd (located v (Nat.le_of_lt bnd))
  obtain ⟨m,h,low,high⟩ := Turns.between t (reached v (Nat.le_of_lt bnd))
    (reached w (Nat.le_of_lt bnd')) lo hi
  obtain ⟨_,d,_,_⟩ := pb.turn.matching low sb
  obtain ⟨l,_,r,sep⟩ := originalParts vt pb b'
  obtain ⟨_,a,r',sep'⟩ := originalParts vs pa a'
  exact ⟨m,h,⟨_,d⟩,_,_,r,sep,r',sep',low,high,
    l.trans (Parts.structural low sb pb.turn),(Parts.structural high (low.sol sb) d).trans a⟩

end Events

end RangeH.Marks.Clock
