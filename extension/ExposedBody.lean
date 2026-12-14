import extension.VeiledBody

/- An operator may need several internal events to expose its lambda.
   Absorb those events into the surrounding application on either end
   of the route between the two exposed bodies. -/
namespace RangeH.Marks.Clock.Events
open L Frontier

private theorem absorbOperator {x y a t : L} {p r : Rank}
    (s : Segment x y) (h : Pop (ap p y a) r t) : Pop (ap p x a) r t := by
  induction s with
  | nil => exact h
  | step e _ ih => exact .more e (ih h)

private theorem liftSegment {x y : L} (h : Segment x y) :
    Segment (liftL Nat.succ x) (liftL Nat.succ y) := by
  have u := h.fillWith (fun i => fresh (Nat.succ i))
  rwa [← fillLift x fresh Nat.succ,← fillLift y fresh Nat.succ,fillId,fillId] at u

private theorem exposeSend {k : Nat} {f g a : Tm} {m : Nat}
    (r : Turns m f g) (h : PureSend (k+1) (.ap f a)) : PureSend (k+1) (.ap g a) := by
  have w : Turns m (wk f) (wk g) := by
    change Turns m (ren Nat.succ f) (ren Nat.succ g)
    rw [← sub_id (ren _ f),← sub_id (ren _ g),sub_ren,sub_ren]
    exact r.subst _
  obtain ⟨_,_,_,_,eq,p,v⟩ := h
  cases eq
  cases p with
  | next d e => exact ⟨_,_,_,_,rfl,.next (w.operator.mp d) e,v⟩

theorem exposedBodyRoute {k n : Nat} {p r s : Rank} {c e : Mode}
    {f b a g u t y : L} {fs rs ys : List Rank}
    (rf : Run f fs) (ef : state f fs.length = lam r c b)
    (z : Run (ap p f a) rs) (h : PureSend (k+1) (ap p f a).raw)
    (j : state (ap p f a) (k+1) = ap s g u)
    {q : Rank} {σ : MapL} (vs : Veil σ)
    (rg : Run y ys) (eg : state y ys.length = lam q e t) (fl : Flow n g (fill σ y)) :
    ∃ w σ', Veil σ' ∧ Route n (rise w b) (rise w (fill σ' t)) := by
  have left := Segment.run rf
  have turns := reached rf (Nat.le_refl _)
  rw [ef] at left turns
  have first := Pop.beta p r c b a
  have start := absorbOperator left first
  have z' : Run (ap p (lam r c b) a) rs := by
    cases z with
    | stop d => exact (d.noPop start).elim
    | next d w =>
      obtain ⟨rfl,rfl⟩ := start.unique d
      exact .next first w
  have j' : state (ap p (lam r c b) a) (k+1) = ap s g u := by
    rw [after start] at j
    rwa [after first]
  obtain ⟨i,l,d,v⟩ := openSent z' (exposeSend turns h) j'
  have mid {x y : L} (flow : Flow n x y) : Flow n (ap i (liftL Nat.succ x) l)
      (ap i (liftL Nat.succ y) l) := by
    induction flow with
    | refl => exact .refl _
    | step p _ ih => exact .step (.app (p.lift _) (.refl _ _)) ih
  let w := join i (tick e q)
  let m := consL (rise (tick e q) l) (fun i => fresh (i+1))
  let σ' := fun a => fill m (shiftL σ a)
  have veil : Veil m := by
    intro a
    cases a with
    | zero => change Red (rise (tick e q) l).raw (.v 0); rwa [rawRise]
    | succ => exact .refl _
  have env : Veil σ' := fun a => (veil.red (x := shiftL σ a)).trans (vs.shift a)
  have last := Pop.beta i q e (liftL (inc Nat.succ) (fill (shiftL σ) t)) l
  rw [fire,plug,fillLift] at last
  have eq : (fun a => consL (rise (tick e q) l) fresh (inc Nat.succ a)) = m := by
    funext a; cases a <;> rfl
  rw [eq,fillFill] at last
  have right := Segment.run rg
  rw [eg] at right
  have step := (absorbOperator (liftSegment (right.fillWith σ)) last).raised w
  rw [riseRise,show join w (join i (tick e q)) = w by simp [w,join]] at step
  exact ⟨w,σ',env,_,_,d.raised w,(mid fl).raise w,.step step (.nil _)⟩

end RangeH.Marks.Clock.Events
