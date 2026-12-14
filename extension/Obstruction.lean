import extension.Comparison

/- Size after pruning all unsolvable subterms. A counterexample needs
   unbounded growth even if reductions in erased subterms are ignored. -/
namespace RangeH.Marks
open Tm Frontier

open Classical in
noncomputable def liveSize : Tm → Nat
  | v _ => 1
  | lam t => if Sol (lam t) then liveSize t + 1 else 0
  | ap f x => if Sol (ap f x) then liveSize f + liveSize x + 1 else 0

variable {a b : Tm}

theorem liveZero : liveSize a = 0 ↔ ¬ Sol a := by
  cases a with
  | v => simp [liveSize,show ∀ i, Sol (v i) from fun _ => .var _ _]
  | ap => rw [liveSize]; split <;> simp_all
  | lam => rw [liveSize]; split <;> simp_all

private theorem fromHole (u : ¬ Sol a) (b) :
    liveSize a < liveSize b ∨ (liveSize a = liveSize b ∧ Twin a b) := by
  rw [liveZero.mpr u]
  by_cases h : liveSize b = 0
  · exact .inr ⟨h.symm,.erase u (fun _ => liveZero.mp h)⟩
  exact .inl (by omega)

/-- Along a structural approximation a change of H-class increases the pruned size. -/
theorem liveCompare (e : Approx a b) :
    liveSize a < liveSize b ∨ (liveSize a = liveSize b ∧ Twin a b) := by
  induction e with
  | var i => exact .inr ⟨rfl,.var _⟩
  | erase u _ => exact fromHole u _
  | @abs a b e ih =>
    by_cases s : Sol (lam a)
    · have t := (Shape.abs e).sol s
      rw [liveSize,liveSize,if_pos s,if_pos t]
      rcases ih with l|⟨h,k⟩
      · exact .inl (by omega)
      exact .inr ⟨by omega,.abs k⟩
    exact fromHole s _
  | @app f g a b e d ih ik =>
    by_cases s : Sol (ap f a)
    · have t := (Shape.app e d).sol s
      rw [liveSize,liveSize,if_pos s,if_pos t]
      rcases ih with l|⟨h,k⟩ <;> rcases ik with u|⟨i,j⟩
      · exact .inl (by omega)
      · exact .inl (by omega)
      · exact .inl (by omega)
      exact .inr ⟨by omega,.app k j⟩
    exact fromHole s _

/-- Any natural number measure growing strictly across structural
    approximations between distinct, mutually comparable H-classes. -/
def Grows (size : Tm → Nat) :=
  ∀ {a b}, Approx a b → Below b a → (¬ H a b) → size a < size b

/-- Copy every further reduction on the right to the left. The
    separation of H-classes, and hence strict growth, persists. -/
private theorem gain {size n} (g : Grows size) (e : Approx a b) (back : Below b a)
    (ne : ¬ H a b) (bound : ∀ t, Red a t → n ≤ size t) :
    ∀ t, Red b t → n+1 ≤ size t := by
  intro t r
  obtain ⟨u,p,k⟩ := followRight e r
  exact Nat.lt_of_le_of_lt (bound u p) (g k ((Below.congr r.eqH p.eqH).mp back)
    (fun h => ne (p.eqH.trans (h.trans r.eqH.symm))))

/-- From any reduct of a bad pair one can force any lower bound on
    the measure of every subsequent reduct. -/
theorem Grows.unbounded {size} (g : Grows size)
    (l : Below a b) (r : Below b a) (ne : ¬ H a b)
    (n) {u} (p : Red a u) : ∃ x, Red u x ∧ ∀ y, Red x y → n ≤ size y := by
  induction n with
  | zero => exact ⟨_,.refl _,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨t,q,h⟩ := ih
    have et := (p.trans q).eqH
    obtain ⟨x,y,z,i,j,k,e,d⟩ :=
      sandwich (Below.trans (.eq et.symm) l) (r.trans (.eq et))
    have ex := et.trans i.eqH
    have ez := et.trans k.eqH
    have gy := gain g e ((Below.congr j.eqH ex).mp r)
      (fun m => ne (ex.trans (m.trans j.eqH.symm))) (fun _ s => h _ (i.trans s))
    have gz := gain g d ((Below.congr ez j.eqH).mp l)
      (fun m => ne (ez.trans (m.symm.trans j.eqH.symm))) gy
    exact ⟨z,q.trans k,fun _ s => Nat.le_of_succ_le (gz _ s)⟩

theorem liveGrows : Grows liveSize := by
  intro a b e _ ne
  rcases liveCompare e with h|⟨_,t⟩
  · exact h
  exact (ne t.eqH).elim

theorem unbounded (l : Below a b) (r : Below b a) (ne : ¬ H a b)
    (n) {u} (p : Red a u) : ∃ x, Red u x ∧ ∀ y, Red x y → n ≤ liveSize y :=
  liveGrows.unbounded l r ne n p

/-- Thus a single cone containing arbitrarily late reducts of bounded
    live size rules out any distinct mutually comparable partner. -/
theorem boundedCriterion (l : Below a b) (r : Below b a) {u} (p : Red a u)
    (k : Nat) (small : ∀ x, Red u x → ∃ y, Red x y ∧ liveSize y ≤ k) : H a b := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,q,h⟩ := unbounded l r ne (k+1) p
  obtain ⟨y,s,e⟩ := small x q
  exact Nat.not_succ_le_self k (Nat.le_trans (h y s) e)

/-- A finite normal form with arbitrary unsolvables at its holes.
    Applications outside the holes must have a variable-headed spine. -/
inductive PartialNormal : Tm → Prop where
  | hole {t} : (¬ Sol t) → PartialNormal t
  | var (i) : PartialNormal (v i)
  | abs {t} : PartialNormal t → PartialNormal (lam t)
  | app {f x} : Neutral f → PartialNormal f → PartialNormal x → PartialNormal (ap f x)

theorem PartialNormal.bound (h : PartialNormal a) (p : Red a b) :
    liveSize b ≤ weight a := by
  induction h generalizing b with
  | hole u =>
    rw [liveZero.mpr (fun s => u (s.back p))]
    exact Nat.zero_le _
  | var i =>
    have same {u t} (r : Red u t) (e : u = v i) : t = v i := by
      induction r with
      | refl => exact e
      | step s _ ih => subst_vars; cases s; exact ih rfl
    rw [same p rfl]
    exact Nat.le_refl _
  | abs _ ih =>
    obtain ⟨_,rfl,r⟩ := Guard.splitLam p
    have k := ih r
    rw [liveSize,weight]
    split <;> omega
  | @app f x neu _ _ ih ik =>
    rcases Guard.splitApp p with ⟨_,_,rfl,r,t⟩|⟨b,r,_⟩
    · have k := ih r
      have l := ik t
      rw [liveSize,weight]
      split <;> omega
    · have preserve {y z} (u : Red y z) (n : Neutral y) : Neutral z := by
        induction u with
        | refl => exact n
        | step s _ j => exact j (n.par s)
      cases preserve r neu

theorem partialNormalCriterion (l : Below a b) (r : Below b a)
    {t} (eq : H a t) (h : PartialNormal t) : H a b := by
  have p := (Below.congr eq (.refl _)).mp l
  have q := (Below.congr (.refl _) eq).mp r
  exact eq.trans (boundedCriterion p q (.refl t) (weight t)
    (fun x s => ⟨x,.refl _,h.bound s⟩))

end RangeH.Marks
