import extension.VeiledChart

/- At a retained event the operator exposes a lambda. Its run
   therefore cannot end in a bare variable. This applies again
   at each nested event, preserving both depth and rank. -/
namespace RangeH.Marks.Clock.Events
open L Frontier

variable {i j k l m n d : Nat} {x y a b : L} {rs ps qs : List Rank}
  {f g p : Nat → Nat} {σ τ : MapL} {q : Rank}

private def Carries (m j : Nat) (x y : L) :=
  ∀ ⦃z⦄, Nest m j x z → ∃ u, Nest m j y u ∧ Parts z u

private theorem throughVeil (h : Veil σ) (p : Pop x q y) (m j) :
    Carries m j x (fill σ x) ∧ Carries m j (fill σ x) x := by
  induction j generalizing x y q with
  | zero =>
    obtain ⟨_,f,a,rfl⟩ := p.source
    have u := (h.red (x := f)).eqH
    have v := (h.red (x := a)).eqH
    constructor
    · intro _ g
      cases g
      exact ⟨_,.here ..,Parts.apps.mpr ⟨.eq u.symm,.eq v.symm⟩⟩
    intro _ g
    rw [fill] at g
    cases g
    exact ⟨_,.here ..,Parts.apps.mpr ⟨.eq u,.eq v⟩⟩
  | succ j ih =>
    obtain ⟨_,f,a,rfl⟩ := p.source
    obtain ⟨rs,_,_,r,e,_⟩ := exposeLambda p rfl
    have rf : Rooted f.raw := by
      intro i k
      obtain ⟨_,d⟩ := endsAtVariable r k
      rw [e] at d
      cases d
    have w := h.run r rf
    have rank (i) (l : i < rs.length) : score (fill σ f) i = score f i := by
      obtain ⟨_,u⟩ := get r l
      rw [score,h.state r rf (Nat.le_of_lt l),fired (u.substitute σ)]
    constructor
    · intro _ g
      cases g with | inner t l c g =>
      cases r.unique t
      obtain ⟨_,u⟩ := get r l
      obtain ⟨_,d,b⟩ := (ih u).1 g
      rw [← h.state r rf (Nat.le_of_lt l)] at d
      exact ⟨_,.inner w l (by rwa [rank _ l]) d,b⟩
    intro _ g
    rw [fill] at g
    cases g with | inner t l c g =>
    cases w.unique t
    obtain ⟨_,u⟩ := get r l
    rw [h.state r rf (Nat.le_of_lt l)] at g
    obtain ⟨_,d,b⟩ := (ih u).2 g
    exact ⟨_,.inner r l (by rwa [← rank _ l]) d,b⟩

private theorem viaSplit (h : Veil σ) (p : Pop a q b) (u : Split n x (fill σ a))
    (s : Sol x.raw) (le : n ≤ m) (j) : Carries m j x a ∧ Carries m j a x := by
  obtain ⟨f,g⟩ := throughVeil h p m j
  constructor
  · intro _ e
    obtain ⟨_,k,l⟩ := e.project u s le
    obtain ⟨_,v,w⟩ := g k
    exact ⟨_,v,l.trans w⟩
  intro _ e
  obtain ⟨_,k,l⟩ := f e
  obtain ⟨_,v,w⟩ := k.pull u s
  exact ⟨_,v,l.trans w⟩

private theorem transferHot (h : Carries m 1 x y) (e : Hot m x) : Hot m y := by
  obtain ⟨_,_,_,_,_,rfl,r,l,c⟩ := e
  obtain ⟨_,p⟩ := get r l
  obtain ⟨_,_,_,z⟩ := p.source
  obtain ⟨_,b,_⟩ := h (.inner r l c (z.symm ▸ Nest.here ..))
  cases b with | inner w i t => exact ⟨_,_,_,_,_,rfl,w,i,t⟩

private theorem travel {F : Nat → Nat → Prop} {c : Nat}
    (step : ∀ i, i < l → ∀ t, n ≤ t →
      (F i (t+c) → F (i+1) t) ∧ (F (i+1) (t+c) → F i t))
    (start : F j (n+k*c)) (hj : j ≤ l) (hi : i ≤ l) (left : j ≤ i+k) (right : i ≤ j+k) :
    ∃ t, F i t := by
  induction k generalizing j with
  | zero =>
    have : i = j := by omega
    exact ⟨_,this.symm ▸ start⟩
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at start
    rcases Nat.lt_trichotomy j i with h|rfl|h
    · exact ih ((step j (by omega) _ (by omega)).1 start) (by omega) (by omega) (by omega)
    · exact ⟨_,start⟩
    cases j with
    | zero => omega
    | succ j =>
      exact ih ((step j (by omega) _ (by omega)).2 start) (by omega) (by omega) (by omega)

theorem veiledInnerChain (h : Link Eq x y) (s : Sol x.raw) (r : Run x rs)
    (u : Chart n rs.length ps.length x (fill σ a) f)
    (z : Chart n rs.length ps.length y (fill τ b) g)
    (e : Link (Spread d) b a) (t : Sol b.raw)
    (v : Run b ps) (w : Run a qs) (len : ps.length = qs.length)
    (vs : Veil σ) (vt : Veil τ) (ra : Rooted a.raw) (rb : Rooted b.raw)
    (chain : Chain g f ps.length l p) (fire : Hot (n+k*(d+d)) (state x (p j)))
    (hk : 0 < l) (hj : j ≤ l) (i : Nat) (hi : i ≤ l) (left : j ≤ i+k) (right : i ≤ j+k) :
    Inner (state x (p i)).raw ∧ Inner (state y (p i)).raw := by
  have valid (a) (la : a ≤ l) : p a < rs.length := by
    cases l with
    | zero => omega
    | succ => exact Chain.traceBounds u.bound z.bound chain la
  have live (a) (la : a ≤ l) := s.fwd (located r (Nat.le_of_lt (valid a la)))
  have same (a) (la : a ≤ l) := (compare stableEq h s r (Nat.le_of_lt (valid a la))).1
  have step (a) (la : a < l) (m) (le : n ≤ m) :
      (Hot (m+(d+d)) (state x (p a)) → Hot m (state x (p (a+1)))) ∧
      (Hot (m+(d+d)) (state x (p (a+1))) → Hot m (state x (p a))) := by
    obtain ⟨j,bnd,gj,fj⟩ := chain.edge _ la
    have bnd' := Nat.lt_of_lt_of_eq bnd len
    have sf := u.split _ bnd
    have sg := z.split _ bnd
    rw [fj,vs.state w ra (Nat.le_of_lt bnd')] at sf
    rw [gj,vt.state v rb (Nat.le_of_lt bnd)] at sg
    obtain ⟨_,pa⟩ := get w bnd'
    obtain ⟨_,pb⟩ := get v bnd
    have ax := live _ (Nat.le_of_lt la)
    have eq := same _ (Nat.le_of_lt la)
    have moveX {m} (l : n ≤ m) := viaSplit vs pa sf (live _ la) l 1
    have moveY {m} (l : n ≤ m) := viaSplit vt pb sg (eq.raw.sol ax) l 1
    have mid := Hot.shift (m := m) (compare (spreadStable d) e t v (Nat.le_of_lt bnd)).1
      (t.fwd (located v (Nat.le_of_lt bnd)))
    have big : n ≤ m+(d+d) := by omega
    constructor
    · intro k
      exact transferHot (moveX le).2 (mid.1
        (transferHot (moveY big).1 ((Hot.same eq ax).mp k)))
    intro k
    exact (Hot.same eq ax).mpr (transferHot (moveY le).2
      (mid.2 (transferHot (moveX big).1 k)))
  obtain ⟨_,hot⟩ := travel (F := fun i t => Hot t (state x (p i))) step fire hj hi left right
  exact ⟨hot.inner,((Hot.same (same _ hi) (live _ hi)).mp hot).inner⟩

private theorem pairThread {F : Nat → Tm → Tm → Prop}
    (start : ∃ z w, F 0 z w)
    (step : ∀ i z w, i < k → F i z w → ∃ a b, F (i+1) a b ∧ Parts w a) :
    ∃ z w : Nat → Tm, (∀ i, i ≤ k → F i (z i) (w i)) ∧ ∀ i, i < k → Parts (w i) (z (i+1)) := by
  let T (i : Nat) := {z : Tm × Tm // i ≤ k → F i z.1 z.2}
  have next (i) (s : T i) : ∃ t : T (i+1), i < k → Parts s.val.2 t.val.1 := by
    by_cases l : i < k
    · obtain ⟨a,b,p,q⟩ := step i _ _ l (s.property (Nat.le_of_lt l))
      exact ⟨⟨(a,b),fun _ => p⟩,fun _ => q⟩
    exact ⟨⟨s.val,fun g => (l g).elim⟩,fun g => (l g).elim⟩
  obtain ⟨a,b,h⟩ := start
  let f (i) := Nat.rec (motive := T) ⟨(a,b),fun _ => h⟩ (fun j t => (next j t).choose) i
  exact ⟨fun i => (f i).val.1,fun i => (f i).val.2,fun i => (f i).property,
    fun i => (next i (f i)).choose_spec⟩

theorem veiledDemandRows {offset lower : Nat} (h : Link Eq x y) (s : Sol x.raw) (r : Run x rs)
    (u : Chart n rs.length ps.length x (fill σ a) f)
    (z : Chart n rs.length ps.length y (fill τ b) g)
    (e : Link (Spread d) b a) (t : Sol b.raw)
    (v : Run b ps) (w : Run a qs) (len : ps.length = qs.length)
    (vs : Veil σ) (vt : Veil τ) (ra : Rooted a.raw) (rb : Rooted b.raw)
    (chain : Chain g f ps.length (offset+k) p)
    (fire : ∃ j z, lower ≤ j ∧ Nest (n+k*(d+d)) j (state x (p offset)) z ∧ Required z)
    (hk : 0 < offset+k) :
    ∃ j z w, lower ≤ j ∧
      RowFrom offset k j (fun i => (state x (p i)).raw) z ∧
      RowFrom offset k j (fun i => (state y (p i)).raw) w ∧
      (∀ i, i ≤ k → Approx (z i) (w i) ∧ Parts (z i) (w i)) ∧
      ∀ i, i < k → Parts (w i) (z (i+1)) := by
  obtain ⟨j,z₀,bound,ns,rq⟩ := fire
  let X (i : Nat) := state x (p (offset+i))
  let Y (i : Nat) := state y (p (offset+i))
  let M (i : Nat) := n+(k-i)*(d+d)
  let P (i : Nat) (t : L) (z : Tm) := Nest (M i) j t z ∧ Required z
  let F (i : Nat) (z w : Tm) := P i (X i) z ∧ P i (Y i) w ∧ Approx z w ∧ Parts z w
  have valid (i) (l : i ≤ k) : p (offset+i) < rs.length := by
    have pos : offset+k=offset+k-1+1 := by omega
    rw [pos] at chain
    exact Chain.traceBounds u.bound z.bound chain (by omega)
  have src (i) (l : i ≤ k) : Sol (X i).raw :=
    s.fwd (located r (Nat.le_of_lt (valid i l)))
  have along (i) (l : i ≤ k) : Link Eq (X i) (Y i) :=
    (compare stableEq h s r (Nat.le_of_lt (valid i l))).1
  have same {i a} (l : i ≤ k) (q : P i (X i) a) : ∃ b, F i a b := by
    obtain ⟨_,p,l',b⟩ := q.1.same (along _ l) (src _ l)
    exact ⟨_,q,⟨p,q.2.mono (q.1.live (src _ l)) b⟩,l',b⟩
  have step (i c u') (l : i < k) (q : F i c u') : ∃ a b, F (i+1) a b ∧ Parts u' a := by
    obtain ⟨o,bnd,go,fo⟩ := chain.edge (offset+i) (by omega)
    have bnd' := Nat.lt_of_lt_of_eq bnd len
    have sf := u.split _ bnd
    have sg := z.split _ bnd
    rw [fo,Nat.add_assoc,vs.state w ra (Nat.le_of_lt bnd')] at sf
    rw [go,vt.state v rb (Nat.le_of_lt bnd)] at sg
    obtain ⟨_,pa⟩ := get w bnd'
    obtain ⟨_,pb⟩ := get v bnd
    have sy := (along _ (Nat.le_of_lt l)).raw.sol (src _ (Nat.le_of_lt l))
    obtain ⟨_,b₁,d₁⟩ := (viaSplit vt pb sg sy (Nat.le_add_right ..) j).1 q.2.1.1
    have move ⦃p q : Rank⦄ (e : Spread d p q) (h : M i ≤ height p) :
        M (i+1) ≤ height q := by
      have := e.heights
      unfold M at *
      rw [show k-i=k-(i+1)+1 by omega,Nat.succ_mul] at h
      omega
    have link := (compare (spreadStable d) e t v (Nat.le_of_lt bnd)).1
    obtain ⟨_,a₁,_,d₂⟩ := b₁.across link (t.fwd (located v (Nat.le_of_lt bnd)))
      (spreadStable d) move
    obtain ⟨_,a₂,d₃⟩ := (viaSplit vs pa sf (src _ l) (Nat.le_add_right ..) j).2 a₁
    have across := d₁.trans (d₂.trans d₃)
    obtain ⟨_,next⟩ := same l ⟨a₂,q.2.1.2.mono (q.2.1.1.live sy) across⟩
    exact ⟨_,_,next,across⟩
  obtain ⟨z,w,both,cross⟩ := pairThread (F := F) ⟨z₀,same (Nat.zero_le _) ⟨ns,rq⟩⟩ step
  exact ⟨j,z,w,bound,⟨fun i l => ⟨(both i l).1.1.during,(both i l).1.2⟩,
    fun i l => (both i (Nat.le_of_lt l)).2.2.2.trans (cross i l)⟩,
    ⟨fun i l => ⟨(both i l).2.1.1.during,(both i l).2.1.2⟩,
    fun i l => (cross i l).trans (both (i+1) l).2.2.2⟩,fun i l => (both i l).2.2,cross⟩

end RangeH.Marks.Clock.Events
