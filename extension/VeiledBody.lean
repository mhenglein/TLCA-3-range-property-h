import extension.Veil

/- The next operator is independent of the fresh variable. Its
   argument need only reduce back to that variable. After firing
   the projected operator, keep this argument in the environment. -/
namespace RangeH.Marks.Clock
open L Frontier

def PureSend (n : Nat) (x : Tm) :=
  ∃ f a g u, x = .ap f a ∧ Turns n (.ap (wk f) (.v 0)) (.ap (wk g) u) ∧ Red u (.v 0)

theorem PureSend.sends {n x} (h : PureSend n x) : Sends n x := by
  obtain ⟨_,_,_,_,e,p,q⟩ := h
  exact ⟨_,_,_,_,e,p,q⟩

theorem PureSend.separate {n x} (h : PureSend n x) : SeparateReturn n x := by
  obtain ⟨_,_,_,_,e,p,q⟩ := h
  exact ⟨_,_,_,_,_,e,p,q,.refl _⟩

namespace Events

private theorem traceBody {x : L} {k : Nat} {t : Tm} (h : Turns k x.raw t)
    (s : MapL) (p : Rank) {rs} (r : Run (rise p (fill s x)) rs) :
    ∃ y, y.raw = t ∧ Segment x y ∧ state (rise p (fill s x)) k = rise p (fill s y) := by
  generalize eq : x.raw = u at h
  induction h generalizing x rs with
  | nil => exact ⟨_,eq,.nil _,rfl⟩
  | next l _ ih =>
    obtain ⟨_,_,z,k⟩ := l.label _ eq
    have e := (z.substitute s).raised p
    cases r with
    | stop b => exact (b.noPop e).elim
    | next g v =>
      obtain ⟨rfl,rfl⟩ := e.unique g
      obtain ⟨_,a,b,d⟩ := ih v k
      exact ⟨_,a,.step z b,by rw [after e,d]⟩

private theorem liftOrigin {x : L} {t : Tm} {s} (h : x.raw = ren s t) :
    ∃ y, x = liftL s y := by
  induction t generalizing x s with
  | v i =>
    cases x with
    | v p j => cases h; exact ⟨v p i,rfl⟩
    | lam | ap => cases h
  | lam _ ih =>
    cases x with
    | v | ap => cases h
    | lam p c b =>
      obtain ⟨u,rfl⟩ := ih (Tm.lam.inj h)
      exact ⟨lam p c u,rfl⟩
  | ap _ _ ih ik =>
    cases x with
    | v | lam => cases h
    | ap p f a =>
      obtain ⟨g,rfl⟩ := ih (Tm.ap.inj h).1
      obtain ⟨b,rfl⟩ := ik (Tm.ap.inj h).2
      exact ⟨ap p g b,rfl⟩

/- Run the body before substituting the actual argument. The new
   variable occurs only on the right at the endpoint, so the operator
   keeps exactly the labels it has in the actual run. -/
theorem openSent {k : Nat} {p r s : Rank} {c : Mode} {b a g u : L} {rs : List Rank}
    (z : Run (ap p (lam r c b) a) rs) (h : PureSend (k+1) (ap p (lam r c b) a).raw)
    (j : state (ap p (lam r c b) a) (k+1) = ap s g u) :
    ∃ i l, Segment b (ap i (liftL Nat.succ g) l) ∧ Red l.raw (.v 0) := by
  obtain ⟨_,_,t,o,e,h,a'⟩ := h
  cases e
  have first : Turns 1 (.ap (wk (.lam b.raw)) (.v 0)) b.raw := by
    have d := Turn.beta (ren (inc Nat.succ) b.raw) (.v 0)
    rw [Wrap.freshArg] at d
    exact .next d (.nil _)
  have k' : Turns k b.raw (.ap (wk t) o) := first.later h (by omega)
  have pop := Pop.beta p r c b a
  rw [after pop] at j
  obtain ⟨_,w,_⟩ := tail z (i := 1) (by cases z with
    | stop d => exact (d.noPop pop).elim
    | next => exact Nat.succ_pos _)
  rw [after pop,state] at w
  obtain ⟨y,l,d,m⟩ := traceBody k' (consL (rise (tick c r) a) fresh) (join p (tick c r)) w
  cases y with
  | v | lam => cases l
  | ap i f x =>
    obtain ⟨g',rfl⟩ := liftOrigin (Tm.ap.inj l).1
    have same := (L.ap.inj (m.symm.trans j)).2.1
    change fill _ (liftL Nat.succ g') = g at same
    rw [fillLift] at same
    change fill fresh g' = g at same
    rw [fillId] at same
    cases same
    exact ⟨_,_,d,by rwa [(Tm.ap.inj l).2]⟩

end Events

end RangeH.Marks.Clock
