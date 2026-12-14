import extension.DiscardDemand

/- Take the last position reachable by any of the allowed
   descents. A common cut here will permit descent to a child.
   Otherwise a high call must require its argument. -/
namespace RangeH.Marks.Clock
open L Frontier
namespace Events

variable {C : Tm → Tm} {x y z t a b u : L} {m n i j : Nat} {rs : List Rank} {c : Aim}

def ReachableAt (m : Nat) (C : Tm → Tm) (x t : L) (i : Nat) :=
  ∃ u, Descent m u t ∧ Shadow C (state x i) u

def LastAt (m : Nat) (C : Tm → Tm) (x t : L) (n i : Nat) :=
  (i ≤ n ∧ ReachableAt m C x t i) ∧ ∀ j, i < j → j ≤ n → ¬ ReachableAt m C x t j

theorem lastAt (w : Shadow C x t) (m n) : ∃ i, LastAt m C x t n i := by
  have aux (k i) (l : i ≤ n) (b : n ≤ i+k) (a : ReachableAt m C x t i) :
      ∃ i, LastAt m C x t n i := by
    induction k generalizing i with
    | zero => exact ⟨i,⟨l,a⟩,fun _ d e => by omega⟩
    | succ k ih =>
      apply Classical.byContradiction
      intro no
      exact no ⟨i,⟨l,a⟩,fun j d e w => no (ih j e (by omega) w)⟩
  exact aux n 0 (Nat.zero_le _) (by omega) ⟨_,.inl rfl,w⟩

theorem beforeCutRed (s : Slot C) (p : Red x.raw a.raw) (q : Red y.raw b.raw)
    (r : Approx b.raw a.raw) (h : ¬ Focus c C x.raw y.raw a.raw b.raw)
    (e : Red x.raw u.raw) (w : Sync (C z.raw) (C u.raw)) : Sol z.raw := by
  apply Classical.byContradiction
  intro j
  have t := (s.sync (blank z.raw) (show Sync bot z.raw from
    ⟨0,.erase not_sol_bot (fun _ => j)⟩)).trans w
  exact not_sol_bot (Focus.live s p q r h (demandSlot s (.eq e.eqH) t))

theorem beforeCut (s : Slot C) (p : Flow n x a) (q : Flow n y b)
    (r : Approx b.raw a.raw) (h : ¬ Focus c C x.raw y.raw a.raw b.raw)
    (e : Red x.raw u.raw) (w : Sync (C z.raw) (C u.raw)) : Sol z.raw :=
  beforeCutRed s p.raw q.raw r h e w

theorem chooseDemandRed (s : Slot C) (p : Red x.raw a.raw) (q : Red y.raw b.raw)
    (r : Approx b.raw a.raw) (h : ¬ Focus c C x.raw y.raw a.raw b.raw)
    (w : Shadow C x t) (g : Run x rs) (m) :
    Choice m rs.length x (LastAt m C x t rs.length)
      (fun i => ¬ IdentityCall (state x i).raw ∧ Charge m (state x i)) := by
  obtain ⟨i,d⟩ := lastAt w m rs.length
  have b := d.1.1
  rcases Nat.lt_or_eq_of_le b with l|rfl
  · have z : ¬ Quiet m (state x i) := by
      intro quiet
      obtain ⟨u,v,_,a,k,j⟩ := d.1.2
      have sz := beforeCutRed s p q r h (located g b) j
      obtain ⟨_,e,o⟩ := tail g b
      obtain ⟨t',_,c,f,y,z⟩ := forward s a sz j k e (by omega) quiet (advance m u)
      exact d.2 (i+t') (by omega) (by omega) ⟨_,.inr (v.extend y),by rw [add]; exact z⟩
    have high : m ≤ height (score x i) := Classical.byContradiction
      fun low => z (fun k => (low k).elim)
    have ni : ¬ IdentityCall (state x i).raw := fun e => z (fun _ k => (k e).elim)
    exact .inr ⟨_,l,high,d,ni,Classical.byContradiction fun a => z (fun _ _ => a)⟩
  exact .inl d

theorem chooseDemand (s : Slot C) (p : Flow n x a) (q : Flow n y b)
    (r : Approx b.raw a.raw) (h : ¬ Focus c C x.raw y.raw a.raw b.raw)
    (w : Shadow C x t) (g : Run x rs) (m) :
    Choice m rs.length x (LastAt m C x t rs.length)
      (fun i => ¬ IdentityCall (state x i).raw ∧ Charge m (state x i)) :=
  chooseDemandRed s p.raw q.raw r h w g m

end Events

end RangeH.Marks.Clock
