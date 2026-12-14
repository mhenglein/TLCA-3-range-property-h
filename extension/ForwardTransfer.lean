import extension.ForwardCriterion

/- If the fresh variable occurs only as the returned argument,
   the two operators are beta convertible. No eta equation is used. -/
namespace RangeH.Marks.Clock
open Frontier Tm Wrap

def Unshared (n : Nat) (x : Tm) :=
  ∃ f a g, x = ap f a ∧ Turns n (ap (wk f) (v 0)) (ap (wk g) (v 0))

variable {x y z t g f a u : Tm} {m n k i j : Nat}

theorem Unshared.forwards (p : Unshared n x) : Forwards n x := by
  obtain ⟨_,_,_,e,r⟩ := p
  exact ⟨_,_,_,e,r⟩

theorem Turns.later (h : Turns m x y) (p : Turns n x z) (l : m ≤ n) :
    Turns (n-m) y z := by
  induction h generalizing n with
  | nil => exact p
  | next q _ ih =>
    cases p with
    | nil => omega
    | next r w =>
      cases q.unique r
      rw [Nat.succ_sub_succ]
      exact ih w (by omega)

theorem Turns.sameEnd (h : Turns m x y) (p : Turns m x z) : y = z := by
  have eq := h.later p (Nat.le_refl _)
  rw [Nat.sub_self] at eq
  cases eq
  rfl

theorem Turn.eta (p : Turn x y) : H (Wrap.eta (operatorOf x)) (operatorOf x) := by
  induction p with
  | beta => exact (openFn _).eqH
  | @more f g a _ q _ _ ih =>
    have w : Red (Wrap.eta f) (Wrap.eta g) := (q.red.mapRen Nat.succ).apL.lam
    exact w.eqH.trans (ih.trans q.red.eqH.symm)

theorem Unshared.operators (e : Unshared n x) (w : Turns n x y)
    (l : ∃ z, Turn x z) (r : ∃ z, Turn y z) : H (operatorOf x) (operatorOf y) := by
  obtain ⟨f,a,g,rfl,p⟩ := e
  have q := p.subst (push a v)
  change Turns n (ap (inst (wk f) a) a) (ap (inst (wk g) a) a) at q
  rw [inst_wk,inst_wk] at q
  cases w.sameEnd q
  obtain ⟨_,s⟩ := l
  obtain ⟨_,t⟩ := r
  exact s.eta.symm.trans (p.red.lam.eqH.trans t.eta)

theorem operatorApprox (l : Approx x y) (s : Sol x) : Approx (operatorOf x) (operatorOf y) := by
  cases l with
  | erase e => exact (e s).elim
  | app l _ => exact l
  | abs l => exact .abs l
  | var => exact .var _

variable {p : Nat → Nat} {s t : Nat → Tm}

/-- Choose the neighbouring position which comes later in time. -/
def Neighbour (k : Nat) (p : Nat → Nat) (i j : Nat) :=
  i < k+k ∧ (i = k ∧ j = i+1 ∨ i+1 = k ∧ j = i) ∧ p k < p j

theorem OrderedRun.neighbour (o : OrderedRun (k+k) x p s) (h : 0 < k) :
    ∃ i j, Neighbour k p i j := by
  obtain ⟨side,w⟩ := o.order
  cases side with
  | true => exact ⟨k,k+1,by omega,.inl ⟨rfl,rfl⟩,w _ _ (by omega) (by omega)⟩
  | false => exact ⟨k-1,k-1,by omega,.inr ⟨by omega,rfl⟩,w _ _ (by omega) (by omega)⟩

theorem OrderedRun.sameOp (o : OrderedRun (k+k) x p s) (b : Neighbour k p i j)
    (h : Unshared (p j-p k) (s k)) : H (operatorOf (s i)) (operatorOf (s (i+1))) := by
  obtain ⟨l,c,d⟩ := b
  obtain ⟨a,u⟩ := o.source k (by omega)
  obtain ⟨r,v⟩ := o.source j (by omega)
  have e := h.operators (a.later r (Nat.le_of_lt d)) u v
  rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  exact e.symm


theorem ForwardRun.different (w : ForwardRun k x p s) (b : Neighbour k p i j)
    (h : Forwards (p j-p k) (s k)) :
    ∃ u, Below (operatorOf (s i)) u ∧ Below u (operatorOf (s (i+1))) ∧ ¬ H (operatorOf (s i)) u := by
  apply Classical.byContradiction
  intro bad
  apply w.2 i j b.1 b.2.1 b.2.2 h
  exact fun u e d => Classical.byContradiction fun z => bad ⟨u,e,d,z⟩

theorem ForwardRun.transfer (w : ForwardRun k x p s) (b : Neighbour k p i j)
    (h : Unshared (p j-p k) (s k)) : Tied (operatorOf (s k)) := by
  have a := w.1.1.1.1.sameOp b h
  obtain ⟨_,l,r,d⟩ := w.different b h.forwards
  have e : Tied (operatorOf (s i)) := ⟨_,l,r.trans (.eq a.symm),d⟩
  rcases b.2.1 with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact e
  exact e.congr a

theorem ForwardTest.pair (w : ForwardTest .equal k p s t) (b : Neighbour k p i j)
    (seq : Sequence (k+k) x y p s t) (a : Sol x)
    (h : Forwards (p j-p k) (s k))
    (d : i = k ∧ Unshared (p j-p k) (s k) ∨ i+1 = k ∧ Unshared (p j-p k) (t k)) :
    Pair (operatorOf (s k)) (operatorOf (t k)) := by
  refine ⟨operatorApprox (seq.shape _ (by omega)) (a.fwd (seq.positions _ (by omega)).1.red),
    ?_,w i j b.1 b.2.1 b.2.2 h⟩
  have e := (seq.across _ b.1).operators
  rcases d with ⟨rfl,l⟩|⟨rfl,r⟩
  · exact e.trans (.eq ((seq.both a).1.sameOp b l).symm)
  exact (Below.eq ((seq.both a).2.sameOp b r).symm).trans e

end RangeH.Marks.Clock
