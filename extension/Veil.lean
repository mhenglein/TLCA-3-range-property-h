import extension.SentTransfer

/- A substitution whose entries return their own free variables
   preserves the exact run, except at a bare variable endpoint. -/
namespace RangeH.Marks.Clock
open Frontier L
namespace Events

def Veil (s : MapL) := ∀ i, Red (s i).raw (.v i)

def Rooted (x : Tm) := ∀ i, ¬ Red x (.v i)

variable {s : MapL} {x y : L} {i : Nat} {rs : List Rank}

theorem Veil.start : Veil fresh := fun _ => .refl _

theorem Veil.shift (h : Veil s) : Veil (shiftL s) := by
  intro i
  cases i with
  | zero => exact .refl _
  | succ i =>
    rw [shiftL,consL,rawLift]
    exact (h i).mapRen Nat.succ

theorem Veil.red (h : Veil s) : Red (fill s x).raw x.raw := by
  induction x generalizing s with
  | v => rw [fill,rawRise]; exact h _
  | ap _ _ _ a b => exact (a h).ap (b h)
  | lam _ _ _ a => exact (a h.shift).lam

private theorem reachesVar (r : Run x rs) (e : Red x.raw (.v i)) : Spine x := by
  induction r with
  | stop h =>
    obtain ⟨_,d⟩ := endsAtVariable (.stop h) e
    rw [List.length_nil,state] at d
    rw [d]
    exact .var ..
  | next p g ih =>
    obtain ⟨_,d⟩ := endsAtVariable (.next p g) e
    rw [List.length_cons,after p] at d
    exact .earlier p (ih (by have a := located g (Nat.le_refl _); rwa [d] at a))

theorem Veil.spine (h : Veil s) (p : Spine x) : Spine (fill s x) := by
  induction p with
  | var q i =>
    have z : Red (rise q (s i)).raw (.v i) := by rw [rawRise]; exact h i
    obtain ⟨_,r⟩ := runExists (t := rise q (s i)) (Sol.back (.var _ _) z)
    exact reachesVar r z
  | app _ i => exact .app i
  | earlier p _ i => exact .earlier (p.substitute _) i

theorem Veil.run (h : Veil s) (r : Run x rs) (e : Rooted x.raw) : Run (fill s x) rs := by
  induction r with
  | stop a =>
    cases a with
    | var => exact (e _ (.refl _)).elim
    | abs => exact .stop (.abs ..)
    | app a => exact .stop (.app (h.spine a))
  | next p _ ih => exact .next (p.substitute s) (ih (fun _ z => e _ (p.red.trans z)))

theorem Veil.state (_h : Veil s) (r : Run x rs) (e : Rooted x.raw) (l : i ≤ rs.length) :
    Events.state (fill s x) i = fill s (Events.state x i) := by
  induction i generalizing x rs with
  | zero => rfl
  | succ i ih =>
    cases r with
    | stop => cases l
    | next p r =>
      rw [after p,after (p.substitute s)]
      exact ih r (fun _ z => e _ (p.red.trans z)) (Nat.le_of_succ_le_succ l)

end Events

end RangeH.Marks.Clock
