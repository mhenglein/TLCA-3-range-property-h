import extension.BareReturn

/- Test the open call on a fresh variable. The variable must
   appear as the entire argument at the indicated time. Its
   occurrences elsewhere in the result are unrestricted. -/
namespace RangeH.Marks.Clock
open Frontier

def Forwards (n : Nat) (x : Tm) :=
  ∃ f a g, x = .ap f a ∧ Turns n (.ap (wk f) (.v 0)) (.ap g (.v 0))

variable {x y z : Tm} {n : Nat}

theorem Forwards.above (w : Forwards n x) (l : Approx x y) (s : Sol x) :
    Forwards n y := by
  have follow {x y z : Tm} (p : Turns n x z) (l : Approx x y) (s : Sol x) :
      ∃ u, Turns n y u ∧ Approx z u := by
    clear w
    induction p generalizing y with
    | nil => exact ⟨_,.nil _,l⟩
    | next h _ ih =>
      obtain ⟨_,k,q,_⟩ := h.matching l s
      obtain ⟨_,t,e⟩ := ih q (s.fwd h.red)
      exact ⟨_,.next k t,e⟩
  obtain ⟨f,a,g,rfl,w⟩ := w
  have live : Sol (.ap (wk f) (.v 0)) := by
    apply Sol.pull (s := push a Tm.v)
    change Sol (.ap (inst (wk f) a) a)
    rwa [inst_wk]
  cases l with
  | erase h => exact (h s).elim
  | app k _ =>
    obtain ⟨_,t,e⟩ := follow w (.app (k.mapRen Nat.succ) (.var 0)) live
    cases e with
    | erase h => exact (h (live.fwd w.red)).elim
    | app _ l =>
      cases l with
      | erase h => exact (h (.var _ _)).elim
      | var => exact ⟨_,_,_,rfl,t⟩

open L
namespace Events
variable {x y a f : L} {p : Rank} {i j : Nat} {rs : List Rank}

private theorem feed {u : Tm} (h : Turns n x.raw u) (s : MapL) (r : Run (fill s x) rs) :
    ∃ y, y.raw = u ∧ state (fill s x) n = fill s y := by
  generalize eq : x.raw = t at h
  induction h generalizing x rs with
  | nil => exact ⟨_,eq,rfl⟩
  | next l _ ih =>
    obtain ⟨_,_,z,k⟩ := l.label _ eq
    have e := z.substitute s
    cases r with
    | stop b => exact (b.noPop e).elim
    | next g v =>
      obtain ⟨rfl,rfl⟩ := e.unique g
      rw [after e]
      exact ih v k

theorem forwardsAt (r : Run (ap p f a) rs)
    (h : Forwards n (ap p f a).raw) :
    ∃ q g b, state (ap p f a) n = ap q g (rise b a) := by
  obtain ⟨_,_,g,e,k⟩ := h
  cases e
  let t := ap p (liftL Nat.succ f) (fresh 0)
  let s := consL a fresh
  have eq : fill s t = ap p f a := by
    change ap _ (fill s (liftL Nat.succ f)) (rise zero a) = _
    rw [fillLift,riseZero]
    exact congrArg (fun x => ap p x a) (fillId f)
  have d : Turns n t.raw (.ap g (.v 0)) := by
    change Turns _ (.ap (liftL Nat.succ f).raw (.v 0)) _
    rwa [rawLift]
  rw [← eq] at r ⊢
  obtain ⟨y,e,w⟩ := feed d s r
  cases y with
  | v | lam => cases e
  | ap q u b =>
    cases b with
    | lam | ap => cases e
    | v =>
      cases e
      exact ⟨_,_,_,w⟩

theorem forwardsLater (r : Run x rs) (u : i ≤ rs.length) (d : i ≤ j)
    (e : state x i = ap p f a) (k : Forwards (j-i) (state x i).raw) :
    ∃ q g b, state x j = ap q g (rise b a) := by
  obtain ⟨_,v,_⟩ := tail r u
  have z : state x j = state (state x i) (j-i) := by rw [← add,Nat.add_sub_of_le d]
  rw [z,e]
  rw [e] at v k
  exact forwardsAt v k

end Events

end RangeH.Marks.Clock
