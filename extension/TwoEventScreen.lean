import extension.TwoEventRoute

/- Restrict the history comparison to any pruning which agrees
   with the lower endpoint at a common development stage. -/
namespace RangeH.Marks.Clock.TwoEvent.History
open RangeH.Marks.Clock.TwoEvent.History.L
open Frontier

variable {R : Word → Word → Prop} {P Q : List Word} {x y a b t : L}

def develop : L → L
  | v p i => v p i
  | lam p b => lam p (develop b)
  | ap p (lam r b) x => fire p r (develop b) (develop x)
  | ap p f x => ap p (develop f) (develop x)

def repeatD : Nat → L → L
  | 0, x => x
  | n+1, x => repeatD n (develop x)

theorem develop.raw (x) : (develop x).raw = pass x.raw := by
  induction x with
  | v => rfl
  | lam _ _ i => exact congrArg Tm.lam i
  | ap p f x i j =>
    cases f with
    | lam r b =>
      change Tm.lam (develop b).raw = Tm.lam (pass b.raw) at i
      have h := Tm.lam.inj i
      rw [develop,rawFire,h,j]
      rfl
    | v | ap =>
      change Tm.ap (develop _).raw (develop x).raw = Tm.ap (pass _) (pass _)
      rw [i,j]; rfl

theorem repeatD.raw (n x) : (repeatD n x).raw = passes n x.raw := by
  induction n generalizing x with
  | zero => rfl
  | succ n i => rw [repeatD,i,develop.raw,passes]

private theorem developStep (x) : ∃ P, Batch P x (develop x) := by
  induction x with
  | v => exact ⟨[],.var _ _⟩
  | lam _ _ i => obtain ⟨_,d⟩ := i; exact ⟨_,.abs d⟩
  | ap p f a i j =>
    obtain ⟨P,h⟩ := i
    obtain ⟨Q,k⟩ := j
    cases f with
    | lam r b =>
      cases h with | abs h =>
      exact ⟨r.log::(P++Q),.beta (List.mem_cons_self ..)
        (h.mono (fun _ e => List.mem_cons_of_mem _ (List.mem_append_left _ e)))
        (k.mono (fun _ e => List.mem_cons_of_mem _ (List.mem_append_right _ e)))⟩
    | v | ap =>
      exact ⟨P++Q,.app (h.mono (List.subset_append_left ..)) (k.mono (List.subset_append_right ..))⟩

theorem Trip.concat (h : Trip P x y) (k : Trip Q y t) : Trip (P++Q) x t := by
  induction h with
  | refl => exact k.mono (List.subset_append_right ..)
  | step p _ i => exact .step (p.mono (List.subset_append_left ..)) (i k)

theorem Trip.develops (h : Trip P x y) (n) : ∃ Q, Trip Q x (repeatD n y) := by
  induction n generalizing y P with
  | zero => exact ⟨_,h⟩
  | succ n i =>
    obtain ⟨Q,d⟩ := developStep y
    exact i (h.concat (show Trip Q y _ from .step d (.refl _)))

theorem Match.develop (s : ClosedUnder R) (h : Match R x y) :
    Match R (develop x) (develop y) := by
  induction h with
  | erase n => exact .erase (by rw [develop.raw]; exact fun h => n ((solPass _).mp h))
  | var _ e => exact .var _ e
  | abs e _ i => exact .abs e i
  | app e f _ i j =>
    cases f with
    | erase d => exact .erase (by rw [develop.raw]; exact fun h => d ((solPass _).mp h).left)
    | var | app => exact .app e i j
    | abs k =>
      cases i with
      | erase d =>
        exact .erase (by rw [develop.raw]
                         intro h
                         apply d
                         rw [develop.raw]
                         exact (solPass _).mpr ((solPass _).mp h).left)
      | abs _ w => exact Match.fired s e k w j

theorem Match.repeated (s : ClosedUnder R) (h : Match R x y) (n) :
    Match R (repeatD n x) (repeatD n y) := by
  induction n generalizing x y with
  | zero => exact h
  | succ n i => exact i (h.develop s)

private theorem restore (e : Match Eq t b) (u : Twin t.raw b.raw) (k : Match R t a) :
    Match R b a := by
  induction e generalizing a with
  | erase h => exact .erase (fun g => h (u.flip.sol g))
  | var _ e =>
    cases k with
    | erase h => exact (h (.var _ _)).elim
    | var _ j => exact .var _ (e ▸ j)
  | abs e _ i =>
    cases u with
    | erase _ b => exact .erase (b rfl)
    | abs u =>
      cases k with
      | erase h => exact .erase (fun g => h ((Twin.flip (Shape.abs u)).sol g))
      | abs j d => exact .abs (e ▸ j) (i u d)
  | app e _ _ i j =>
    cases u with
    | erase _ b => exact .erase (b rfl)
    | app u v =>
      cases k with
      | erase h => exact .erase (fun g => h ((Twin.flip (Shape.app u v)).sol g))
      | app d f w => exact .app (e ▸ d) (i u f) (j v w)

/-- A final match need only hold on a pruning of the lower term
    which agrees with it at some common stage. The finite sets of
    fired words may grow under the common extension. -/
theorem screen (s : ClosedUnder R) (l : Match Eq x y) (p : Trip P x a) (q : Trip Q y b)
    (e : Match Eq t b) (u : Sync t.raw b.raw) (k : Match R t a)
    (cap : ∀ P Q, ∃ m, ∀ h, Between R P Q h → Operand.fuel h < m) :
    Sync x.raw y.raw ∧ Sync b.raw a.raw := by
  obtain ⟨n,w⟩ := u
  obtain ⟨P,g⟩ := p.develops n
  obtain ⟨Q,d⟩ := q.develops n
  obtain ⟨_,v⟩ := cap P Q
  have eq : Twin (repeatD n t).raw (repeatD n b).raw := by rwa [repeatD.raw,repeatD.raw]
  have m := restore (e.repeated closedEq n) eq (k.repeated s n)
  have h := counted s l g d m v
  refine ⟨h .source,?_⟩
  have a' : Sync (repeatD n b).raw (repeatD n a).raw := h .target
  rw [repeatD.raw,repeatD.raw] at a'
  obtain ⟨k,j⟩ := a'
  refine ⟨n+k,?_⟩
  have add (t) : passes (n+k) t = passes k (passes n t) := by
    clear w eq m h g d j
    induction n generalizing t with
    | zero => rw [Nat.zero_add]; rfl
    | succ n i => rw [Nat.succ_add,passes,passes]; exact i _
  rwa [add,add]


def toll (i : Nat) := if i = 2 then 1 else 0
def free (_ : Nat) := 0

/-- Positions inspected by the pruning have no operand charges. -/
inductive Light : Tm → L → Prop where
  | var {p : Label} (i) : cost toll p.log = 0 → Light (.v i) (v p i)
  | app {p : Label} {f a : Tm} {g b : L} :
      cost toll p.log = 0 → Light f g → Light a b → Light (.ap f a) (ap p g b)
  | abs {p : Label} {f : Tm} {g : L} : cost toll p.log = 0 → Light f g → Light (.lam f) (lam p g)
  | erase {t : Tm} {x : L} : (¬ Sol t) → Light t x

variable {u v : Tm}

theorem Light.raw (h : Light u x) : Approx u x.raw := by
  induction h with
  | var => exact .var _
  | app _ _ _ i j => exact .app i j
  | abs _ _ i => exact .abs i
  | erase d => exact .erase d (by simp)

theorem Light.down (h : Light u x) (e : Approx v u) : Light v x := by
  induction h generalizing v with
  | var _ k =>
    cases e with
    | var => exact .var _ k
    | erase d => exact .erase d
  | app k _ _ i j =>
    cases e with
    | app a b => exact .app k (i a) (j b)
    | erase d => exact .erase d
  | abs k _ i =>
    cases e with
    | abs a => exact .abs k (i a)
    | erase d => exact .erase d
  | erase d => exact .erase (fun s => d (e.sol s))

private theorem paint (h : Approx u b.raw) : ∃ t, t.raw = u ∧ Match Eq t b := by
  generalize e : b.raw = v at h
  induction h generalizing b with
  | var => cases b <;> cases e; exact ⟨_,rfl,.var _ rfl⟩
  | erase d =>
    exact ⟨name 0 _,name.raw ..,.erase (by rw [name.raw]; assumption)⟩
  | abs _ i =>
    cases b <;> cases e
    obtain ⟨_,rfl,p⟩ := i rfl
    exact ⟨_,rfl,.abs rfl p⟩
  | app _ _ i j =>
    cases b <;> cases e
    obtain ⟨_,rfl,p⟩ := i rfl
    obtain ⟨_,rfl,q⟩ := j rfl
    exact ⟨_,rfl,.app rfl p q⟩

private theorem zero (p : Word) : cost free p = 0 := by
  induction p <;> simp_all [cost,free]

private theorem increasing (h : Light t.raw b) (e : Match Eq t b) (i : Approx t.raw a.raw) :
    Match (Weights toll free) t a := by
  have up {p q r : Label} (e : p.log = q.log) (h : cost toll q.log = 0) :
      Weights toll free p.log r.log := by simp [Weights,e,h,zero]
  induction e generalizing a with
  | erase d => exact .erase d
  | var _ j =>
    cases h with
    | erase d => exact .erase d
    | var _ n =>
      cases a <;> cases i
      all_goals first | exact .var _ (up j n) | apply Match.erase; assumption
  | abs j _ ih =>
    cases h with
    | erase d => exact .erase d
    | abs n h =>
      cases a <;> cases i
      all_goals first | exact .abs (up j n) (ih h (by assumption)) | apply Match.erase; assumption
  | app j _ _ ih ik =>
    cases h with
    | erase d => exact .erase d
    | app n h k =>
      cases a <;> cases i
      all_goals first | exact .app (up j n) (ih h (by assumption)) (ik k (by assumption))
                      | apply Match.erase; assumption

private theorem decreasing (h : Light t.raw a) : Match (Weights free toll) t a := by
  have down {p q : Label} (h : cost toll q.log = 0) :
      Weights free toll p.log q.log := by simp [Weights,h,zero]
  generalize e : t.raw = z at h
  induction h generalizing t with
  | erase d => exact .erase (e.symm ▸ d)
  | var _ k => cases t <;> cases e; exact .var _ (down k)
  | abs k _ i => cases t <;> cases e; exact .abs (down k) (i rfl)
  | app k _ _ i j => cases t <;> cases e; exact .app (down k) (i rfl) (j rfl)

def Spare (t : L) := ∃ u, Light u t ∧ Sync u t.raw

theorem spared (l : Match Eq x y) (p : Trip P x a) (q : Trip Q y b) (r : Approx b.raw a.raw)
    (k : Spare a ∨ Spare b) : Sync x.raw y.raw ∧ Sync b.raw a.raw := by
  rcases k with ⟨z,c,h⟩|⟨z,c,h⟩
  · obtain ⟨d,m⟩ := commonExists c.raw r
    obtain ⟨t,rfl,g⟩ := paint m.2.1
    exact screen (weightClosed free toll) l p q g (m.sync r h) (decreasing (c.down m.1))
      (chargeCap (by decide : 1 ≤ free 2 + toll 2))
  obtain ⟨t,rfl,g⟩ := paint c.raw
  exact screen (weightClosed toll free) l p q g h (increasing c g (approxTrans c.raw r))
    (chargeCap (by decide : 1 ≤ toll 2 + free 2))

end RangeH.Marks.Clock.TwoEvent.History
