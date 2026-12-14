import extension.ArgumentRoute

/- An unshared call on the new variable exposes a reduction of the
   open body itself. The last call raises the root and the occurrences
   of that variable. Apply those same raises on both sides. -/
namespace RangeH.Marks.Clock.Events
open L Frontier

def Adjust (p r : Rank) (b : L) :=
  rise p (fill (consL (v r 0) (fun i => fresh (i+1))) b)

@[simp] theorem rawAdjust (p r : Rank) (b : L) : (Adjust p r b).raw = b.raw := by
  have h : (fun i => (consL (v r 0) (fun j => fresh (j+1)) i).raw) = Tm.v := by
    funext i; cases i <;> rfl
  rw [Adjust,rawRise,rawFill,h,sub_id]

theorem adjustFlow {n : Nat} {x y : L} (h : Flow n x y) (p r : Rank) :
    Flow n (Adjust p r x) (Adjust p r y) := by
  apply Flow.raise
  induction h with
  | refl => exact .refl _
  | step k _ i => exact .step (k.subst (fun _ => .refl _ _)) i

theorem adjustLink {R : Rank → Rank → Prop} {x y : L} (s : Stable R)
    (h : Link R x y) (p r : Rank) : Link R (Adjust p r x) (Adjust p r y) := by
  apply Link.raise s _ (s.same p)
  apply Link.subst s h
  intro i
  cases i <;> exact .var _ (s.same _)

private theorem twice (p r : Rank) (b : L) : Adjust p r (Adjust p r b) = Adjust p r b := by
  let s := consL (v r 0) (fun i => fresh (i+1))
  have same (t : Rank) : join t t = t := by simp [join]
  have h : (fun i => fill s (s i)) = s := by
    funext i
    cases i with
    | zero => change v (join r r) 0 = v r 0; rw [same]
    | succ i => exact riseZero (s (i+1))
  change rise p (fill s (rise p (fill s b))) = rise p (fill s b)
  rw [fillRise,riseRise,same,fillFill,h]

private theorem track {x : L} {k : Nat} {t : Tm} (h : Turns k x.raw t)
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

private theorem unlift {x : L} {t : Tm} {s} (h : x.raw = ren s t) :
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
private theorem openBody {k : Nat} {p r s : Rank} {c : Mode} {b a g u : L} {rs : List Rank}
    (z : Run (ap p (lam r c b) a) rs) (h : Unshared (k+1) (ap p (lam r c b) a).raw)
    (j : state (ap p (lam r c b) a) (k+1) = ap s g u) :
    ∃ i l, Segment b (ap i (liftL Nat.succ g) (v l 0)) := by
  obtain ⟨_,_,t,e,h⟩ := h
  cases e
  have first : Turns 1 (.ap (wk (.lam b.raw)) (.v 0)) b.raw := by
    have d := Turn.beta (ren (inc Nat.succ) b.raw) (.v 0)
    rw [Wrap.freshArg] at d
    exact .next d (.nil _)
  have k' : Turns k b.raw (.ap (wk t) (.v 0)) := first.later h (by omega)
  have pop := Pop.beta p r c b a
  rw [after pop] at j
  obtain ⟨_,w,_⟩ := tail z (i := 1) (by cases z with
    | stop d => exact (d.noPop pop).elim
    | next => exact Nat.succ_pos _)
  rw [after pop,state] at w
  obtain ⟨y,l,d,m⟩ := track k' (consL (rise (tick c r) a) fresh) (join p (tick c r)) w
  cases y with
  | v | lam => cases l
  | ap i f x =>
    obtain ⟨g',rfl⟩ := unlift (Tm.ap.inj l).1
    have same := (L.ap.inj (m.symm.trans j)).2.1
    change fill _ (liftL Nat.succ g') = g at same
    rw [fillLift] at same
    change fill fresh g' = g at same
    rw [fillId] at same
    cases same
    have hx := (Tm.ap.inj l).2
    cases x with
    | lam | ap => cases hx
    | v => cases hx; exact ⟨_,_,d⟩

/-- Project the operator under the fresh application, then fire it.
    Idempotence absorbs the extra labels from this final event. -/
theorem bodyRoute {k n : Nat} {p r s : Rank} {c e : Mode} {b a g u t : L} {rs : List Rank}
    (z : Run (ap p (lam r c b) a) rs) (h : Unshared (k+1) (ap p (lam r c b) a).raw)
    (j : state (ap p (lam r c b) a) (k+1) = ap s g u)
    {q : Rank} (f : Flow n g (lam q e t)) :
    ∃ w d, Route n (Adjust w d b) (Adjust w d t) := by
  obtain ⟨i,l,d⟩ := openBody z h j
  have mid {x y : L} (flow : Flow n x y) : Flow n (ap i (liftL Nat.succ x) (v l 0))
      (ap i (liftL Nat.succ y) (v l 0)) := by
    induction flow with
    | refl => exact .refl _
    | step p _ ih => exact .step (.app (p.lift _) (.refl _ _)) ih
  let w := join i (tick e q)
  let r' := join (tick e q) l
  let m := consL (v r' 0) (fun i => fresh (i+1))
  have endStep := Pop.beta i q e (liftL (inc Nat.succ) t) (v l 0)
  rw [fire,plug,fillLift] at endStep
  have j' : (fun a => consL (rise (tick e q) (v l 0)) fresh (inc Nat.succ a)) = m := by
    funext a; cases a <;> rfl
  rw [j'] at endStep
  have a' := (endStep.substitute m).raised w
  change Pop _ q (Adjust w r' (Adjust w r' t)) at a'
  rw [twice] at a'
  exact ⟨w,r',_,_,(d.fillWith m).raised w,adjustFlow (mid f) w r',.step a' (.nil _)⟩

end RangeH.Marks.Clock.Events
