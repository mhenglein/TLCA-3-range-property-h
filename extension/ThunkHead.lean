import extension.Thunks

/- A represented argument on the head stack comes in two pieces.
   They are its delayed value and a marker. -/
namespace RangeH.Marks.Thunk
open Tm Frontier

inductive Args : List Tm → List Tm → Prop where
  | nil : Args [] []
  | cons {t x ts xs} (a) : Rep t x → Args ts xs → Args (delay t :: a :: ts) (x :: xs)

variable {t u a b x y d : Tm} {ts xs : List Tm}

theorem delayLive : Sol (delay t) ↔ Sol t := by
  constructor
  · intro h
    cases h with | under h => exact Sol.pullRen h
  exact fun h => (h.back (release ident _)).left

theorem wrapEval (a t ts) : Eval (wrap a t) ts ↔ Eval t ts := by
  constructor
  · intro h
    cases h with | app h =>
    cases h with | pop h =>
    rwa [inst_wk] at h
  intro h
  exact .app (.pop (by rw [inst_wk]; exact h))

private theorem peel (p : Rep t x)
    (v : ∀ i a, x = .v i → Eval (ap (.v i) a) ts)
    (f : ∀ ⦃u b⦄, x = lam b → Rep u b → Eval (lam (delay u)) ts)
    (g : ∀ ⦃u z w b a⦄, x = ap z b → Rep u z → Rep w b → Eval (ap (ap u (delay w)) a) ts) :
    Eval t ts := by
  induction p with
  | var => exact v _ _ rfl
  | abs h => exact f rfl h
  | app _ h w => exact g rfl h w
  | hold _ _ i => exact (wrapEval ..).mpr (i v f g)

theorem fromOriginal (h : Eval x xs) (p : Rep t x) (e : Args ts xs) : Eval t ts := by
  induction h generalizing t ts with
  | var =>
    apply peel p (fun _ _ _ => .app (.var _ _))
    · intro _ _ eq; cases eq
    intro _ _ _ _ _ eq; cases eq
  | app _ i =>
    apply peel p (fun _ _ _ => .app (.var _ _))
    · intro _ _ eq; cases eq
    intro _ _ _ _ _ eq u w
    cases eq
    exact .app (.app (i u (.cons _ w e)))
  | pop _ i =>
    cases e with | cons a d e =>
    apply peel p (fun _ _ _ => .app (.var _ _))
    · intro u b eq w
      cases eq
      apply Eval.pop
      rw [inst,subDelay]
      apply Eval.pop
      rw [inst_wk]
      exact i (w.plug d) e
    intro _ _ _ _ _ eq; cases eq
  | under _ i =>
    cases e
    apply peel p (fun _ _ _ => .app (.var _ _))
    · intro u b eq w
      cases eq
      exact .under (delayLive.mpr (i w .nil))
    intro _ _ _ _ _ eq; cases eq

theorem toOriginal {n} (h : EvalN t ts n) (p : Rep t x) (e : Args ts xs) : Eval x xs := by
  induction n using Nat.strongRecOn generalizing t ts x xs with
  | ind n i =>
    cases p with
    | var => exact .var _ _
    | app _ d k =>
      cases h with | app h =>
      cases h with | app h =>
      exact .app (i _ (by omega) h d (.cons _ k e))
    | hold _ d =>
      cases h with | app h =>
      cases h with | pop h =>
      rw [inst_wk] at h
      exact i _ (by omega) h d e
    | abs d =>
      cases e with
      | nil =>
        cases h with | under h =>
        cases h with | under h =>
        exact .under (Sol.pullRen (i _ (by omega) h (d.rename Nat.succ) .nil))
      | cons _ k e =>
        cases h with | pop h =>
        rw [inst,subDelay] at h
        cases h with | pop h =>
        rw [inst_wk] at h
        exact .pop (i _ (by omega) h (d.plug k) e)

theorem Rep.live (p : Rep t x) : Sol t ↔ Sol x := by
  constructor
  · intro s
    obtain ⟨_,h⟩ := s.toN
    exact toOriginal h p .nil
  exact fun s => fromOriginal s p .nil

end RangeH.Marks.Thunk
