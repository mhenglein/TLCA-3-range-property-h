import extension.RunWindow

/- Permit the new argument to compute the original one by any
   beta reduction. There may be further copies in the operator. -/
namespace RangeH.Marks.Clock
open Frontier

def Sends (n : Nat) (x : Tm) :=
  ∃ f a g u, x = .ap f a ∧ Turns n (.ap (wk f) (.v 0)) (.ap g u) ∧ Red u (.v 0)

variable {x y z : Tm} {n : Nat}

theorem Sends.above (w : Sends n x) (l : Approx x y) (s : Sol x) :
    Sends n y := by
  obtain ⟨f,a,g,u,rfl,w,b⟩ := w
  have live : Sol (.ap (wk f) (.v 0)) := by
    apply Sol.pull (s := push a Tm.v)
    change Sol (.ap (inst (wk f) a) a)
    rwa [inst_wk]
  cases l with
  | erase h => exact (h s).elim
  | app k _ =>
    obtain ⟨_,t,e⟩ := w.followAbove (.app (k.mapRen Nat.succ) (.var 0)) live
    cases e with
    | erase h => exact (h (live.fwd w.red)).elim
    | app _ l =>
      obtain ⟨_,d,r⟩ := followLeft l b
      cases r with
      | erase h => exact (h (.var _ _)).elim
      | var => exact ⟨_,_,_,_,rfl,t,d⟩

open L
namespace Events
variable {x y a f : L} {p : Rank} {i j : Nat} {rs : List Rank}

theorem Segment.run (r : Run x rs) : Segment x (state x rs.length) := by
  induction r with
  | stop => exact .nil _
  | next h _ ih =>
    rw [List.length_cons,after h]
    exact .step h ih

theorem Segment.fillWith {z} (h : Segment x z) (s : MapL) : Segment (fill s x) (fill s z) := by
  induction h with
  | nil => exact .nil _
  | step p _ i => exact .step (p.substitute s) i

theorem sendsAt (r : Run (ap p f a) rs)
    (h : Sends n (ap p f a).raw) :
    ∃ q g b d, state (ap p f a) n = ap q g d ∧ Segment d (rise b a) := by
  obtain ⟨_,_,g,u,e,k,red⟩ := h
  cases e
  let t := ap p (liftL Nat.succ f) (fresh 0)
  let s := consL a fresh
  have eq : fill s t = ap p f a := by
    change ap _ (fill s (liftL Nat.succ f)) (rise zero a) = _
    rw [fillLift,riseZero]
    exact congrArg (fun x => ap p x a) (fillId f)
  have d : Turns n t.raw (.ap g u) := by
    change Turns _ (.ap (liftL Nat.succ f).raw (.v 0)) _
    rwa [rawLift]
  rw [← eq] at r ⊢
  obtain ⟨y,e,w⟩ := fillAt d s r
  cases y with
  | v | lam => cases e
  | ap q u b =>
    cases e
    obtain ⟨_,v⟩ := runExists (t := b) (Sol.back (.var _ _) red)
    obtain ⟨r,endAt⟩ := endsAtVariable v red
    have seg := (Segment.run v).fillWith s
    rw [endAt] at seg
    exact ⟨_,_,r,_,w,seg⟩

theorem sendsLater (r : Run x rs) (u : i ≤ rs.length) (d : i ≤ j)
    (e : state x i = ap p f a) (k : Sends (j-i) (state x i).raw) :
    ∃ q g b d, state x j = ap q g d ∧ Segment d (rise b a) := by
  obtain ⟨_,v,_⟩ := tail r u
  have z : state x j = state (state x i) (j-i) := by rw [← add,Nat.add_sub_of_le d]
  rw [z,e]
  rw [e] at v k
  exact sendsAt v k

end Events

end RangeH.Marks.Clock
