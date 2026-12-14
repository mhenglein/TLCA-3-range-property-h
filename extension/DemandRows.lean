import extension.DemandChildren

/- Track one required call through the second half of a centred
   shift. The direction here is essential. Demand need not pass
   from a larger application to a smaller one. -/
namespace RangeH.Marks.Clock
open L Frontier

variable {k d : Nat} {t : Tm}

def RowFrom (l k d : Nat) (s z : Nat → Tm) :=
  (∀ i, i ≤ k → During d (s (l+i)) (z i) ∧ Required (z i)) ∧
  ∀ i, i < k → Parts (z i) (z (i+1))

def RowsFrom (l k : Nat) (s t : Nat → Tm) :=
  ∃ d z w, RowFrom l k d s z ∧ RowFrom l k d t w ∧
    (∀ i, i ≤ k → Approx (z i) (w i) ∧ Parts (z i) (w i)) ∧
    ∀ i, i < k → Parts (w i) (z (i+1))

def DemandRow (k d : Nat) (s z : Nat → Tm) := RowFrom k k d s z

def DemandRows (k : Nat) (s t : Nat → Tm) := RowsFrom k k s t

namespace Events

variable {n m j l : Nat} {x y a b : L} {z w : Tm} {rs ps : List Rank} {f g p : Nat → Nat}

theorem Nest.cross (u : Split n y b) (v : Split n x a) (e : Link (Spread d) b a)
    (s : Sol y.raw) (t : Sol x.raw) (r : n ≤ m) (h : Nest (m+(d+d)) j y z) :
    ∃ w, Nest m j x w ∧ Parts z w := by
  obtain ⟨_,a,p⟩ := h.project u s (by omega)
  have move ⦃p q : Rank⦄ (w : Spread d p q) (l : m+(d+d) ≤ height p) :
      m ≤ height q := by have := w.heights; omega
  obtain ⟨_,b,_,q⟩ := a.across e (s.fwd u.1.raw) (spreadStable d) move
  obtain ⟨_,c,r⟩ := b.pull v t
  exact ⟨_,c,p.trans (q.trans r)⟩

private theorem thread {P : Nat → Tm → Prop} {Q : Nat → Tm → Tm → Prop}
    (start : ∃ z, P 0 z)
    (step : ∀ i z, i < k → P i z → ∃ t, Q i z t ∧ P (i+1) t) :
    ∃ z : Nat → Tm, (∀ i, i ≤ k → P i (z i)) ∧ ∀ i, i < k → Q i (z i) (z (i+1)) := by
  induction k with
  | zero =>
    obtain ⟨z,h⟩ := start
    exact ⟨fun _ => z,fun i b => by cases Nat.eq_zero_of_le_zero b; exact h,by omega⟩
  | succ k ih =>
    obtain ⟨z,h,g⟩ := ih (fun _ _ b => step _ _ (by omega))
    obtain ⟨t,q,p⟩ := step k (z k) (by omega) (h k (by omega))
    refine ⟨fun i => if i ≤ k then z i else t,?_,?_⟩
    · intro i l
      dsimp only
      split
      · exact h _ (by omega)
      have e : i = k+1 := by omega
      rwa [e]
    intro i a
    dsimp only
    rw [if_pos (show i ≤ k by omega)]
    split
    · exact g _ (by omega)
    have e : i = k := by omega
    rwa [e]

theorem Chart.demandRows {offset : Nat} (h : Link Eq x y) (s : Sol x.raw) (r : Run x rs)
    (u : Chart n rs.length ps.length x a f) (v : Chart n rs.length ps.length y b g)
    (e : Link (Spread d) b a) (q : Run b ps) (t : Sol b.raw)
    (c : Chain g f ps.length (offset+k) p) (fire : Charge (n+k*(d+d)) (state x (p offset)))
    (hk : 0 < offset+k) :
    RowsFrom offset k (fun i => (state x (p i)).raw) (fun i => (state y (p i)).raw) := by
  obtain ⟨j,z,ns,rq⟩ := fire
  let X (i : Nat) := state x (p (offset+i))
  let Y (i : Nat) := state y (p (offset+i))
  let M (i : Nat) := n+(k-i)*(d+d)
  let P (i : Nat) (z : Tm) := Nest (M i) j (X i) z ∧ Required z
  let Q (i : Nat) (z w : Tm) := Nest (M i) j (Y i) w ∧ Required w ∧ Approx z w ∧ Parts z w
  have valid (i : Nat) (l : i ≤ k) : p (offset+i) < rs.length := by
    have pos : offset+k=offset+k-1+1 := by omega
    rw [pos] at c
    exact Chain.traceBounds u.bound v.bound c (by omega)
  have src (i : Nat) (l : i ≤ k) : Sol (X i).raw :=
    s.fwd (located r (Nat.le_of_lt (valid i l)))
  have along (i : Nat) (l : i ≤ k) : Link Eq (X i) (Y i) :=
    (compare stableEq h s r (Nat.le_of_lt (valid i l))).1
  have same {i z} (l : i ≤ k) (a : P i z) : ∃ w, Q i z w := by
    obtain ⟨_,p,l',b⟩ := a.1.same (along _ l) (src _ l)
    exact ⟨_,p,a.2.mono (a.1.live (src _ l)) b,l',b⟩
  have across {i z w} (l : i < k) (a : Q i z w) : ∃ t, P (i+1) t ∧ Parts w t := by
    obtain ⟨b',l',i',j'⟩ := c.edge (offset+i) (by omega)
    have sg := v.split _ l'
    have sf := u.split _ l'
    rw [i'] at sg
    rw [j',Nat.add_assoc] at sf
    have d' : M i = M (i+1)+(d+d) := by
      unfold M
      rw [show k-i=k-(i+1)+1 by omega,Nat.succ_mul,Nat.add_assoc]
    have b := a.1
    rw [d'] at b
    have sy := (along _ (Nat.le_of_lt l)).raw.sol (src _ (Nat.le_of_lt l))
    obtain ⟨_,w',g'⟩ := Nest.cross sg sf (compare (spreadStable d) e t q (Nat.le_of_lt l')).1
      sy (src _ l) (Nat.le_add_right ..) b
    exact ⟨_,⟨w',a.2.1.mono (a.1.live sy) g'⟩,g'⟩
  have step (i z) (l : i < k) (a : P i z) : ∃ t, (∃ w, Q i z w ∧ Parts w t) ∧ P (i+1) t := by
    obtain ⟨w,e'⟩ := same (Nat.le_of_lt l) a
    obtain ⟨_,q',w'⟩ := across l e'
    exact ⟨_,⟨_,e',w'⟩,q'⟩
  obtain ⟨z,pz,qz⟩ := thread (P := P) (Q := fun i z t => ∃ w, Q i z w ∧ Parts w t)
    ⟨z,ns,rq⟩ step
  have mid (i) : ∃ w, (i ≤ k → Q i (z i) w) ∧ (i < k → Parts w (z (i+1))) := by
    by_cases l : i < k
    · obtain ⟨_,a,b⟩ := qz i l
      exact ⟨_,fun _ => a,fun _ => b⟩
    by_cases l' : i ≤ k
    · obtain ⟨_,a⟩ := same l' (pz i l')
      exact ⟨_,fun _ => a,fun w => (l w).elim⟩
    exact ⟨z i,fun w => (l' w).elim,fun w => (l w).elim⟩
  let w := fun i => (mid i).choose
  have pw (i) (l : i ≤ k) : Q i (z i) (w i) := (mid i).choose_spec.1 l
  have qw (i) (l : i < k) : Parts (w i) (z (i+1)) := (mid i).choose_spec.2 l
  exact ⟨j,z,w,⟨fun i l => ⟨(pz i l).1.during,(pz i l).2⟩,
    fun i l => (pw i (Nat.le_of_lt l)).2.2.2.trans (qw i l)⟩,
    ⟨fun i l => ⟨(pw i l).1.during,(pw i l).2.1⟩,
    fun i l => (qw i l).trans (pw (i+1) l).2.2.2⟩,fun i l => (pw i l).2.2,qw⟩

theorem demandRows (h : Link Eq x y) (s : Sol x.raw) (r : Run x rs)
    (u : Kept n rs.length ps.length x a f) (v : Kept n rs.length ps.length y b g)
    (e : Link (Spread d) b a) (q : Run b ps) (t : Sol b.raw)
    (c : Chain g f ps.length (k+k) p) (fire : Charge (n+k*(d+d)) (state x (p k)))
    (hk : 0 < k) :
    DemandRows k (fun i => (state x (p i)).raw) (fun i => (state y (p i)).raw) :=
  Chart.demandRows h s r u.chart v.chart e q t c fire (by omega)

/-- A call can always be bypassed if every live labelled pruning
    can advance against every extension of that pruning. -/
def Bypass (x : Tm) := ∀ ⦃m : Nat⦄ ⦃a z t : L⦄ ⦃rs : List Rank⦄, a.raw = x →
  Link Eq z a → Link Eq z t → Sol z.raw → Run z rs → 0 < rs.length →
  ∃ i u, 0 < i ∧ i ≤ rs.length ∧ Relation.TransGen (Skip m) u t ∧ Shadow id (state z i) u

theorem cannotBypassRed {C : Tm → Tm} {c : Aim} {t : L} {i : Nat}
    (s : Slot C) (p : Red x.raw a.raw) (q : Red y.raw b.raw)
    (r : Approx b.raw a.raw) (h : ¬ Focus c C x.raw y.raw a.raw b.raw)
    (g : Run x rs) (l : i < rs.length) (w : LastAt m C x t rs.length i) :
    ¬ Bypass (state x i).raw := by
  intro skip
  obtain ⟨_,v,z,a,k,j⟩ := w.1.2
  have sz := beforeCutRed s p q r h (located g w.1.1) j
  obtain ⟨_,e,o⟩ := tail g w.1.1
  obtain ⟨_,u⟩ := runExists sz
  cases (a.equalRun sz u).unique e
  obtain ⟨t',_,c,f,y,z⟩ := skip (m := m) rfl a k sz u (by omega)
  exact w.2 (i+t') (by omega) (by omega)
    ⟨_,.inr (v.extend y),by rw [add]; exact Shadow.along s a sz j u f z⟩

theorem cannotBypass {C : Tm → Tm} {c : Aim} {t : L} {i : Nat}
    (s : Slot C) (p : Flow n x a) (q : Flow n y b)
    (r : Approx b.raw a.raw) (h : ¬ Focus c C x.raw y.raw a.raw b.raw)
    (g : Run x rs) (l : i < rs.length) (w : LastAt m C x t rs.length i) :
    ¬ Bypass (state x i).raw :=
  cannotBypassRed s p.raw q.raw r h g l w

end Events

end RangeH.Marks.Clock
