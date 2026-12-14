import extension.FrontierSize

/- A single finite interval determines a fixed rate of growth under
   complete developments. Its two sides need not take the same number
   of parallel steps. -/
namespace RangeH.Marks
open Tm Frontier

variable {a b x y z : Tm} {c n : Nat}

private theorem passApprox (e : Approx a b) : Approx (pass a) (pass b) := by
  induction e with
  | var i => exact .var _
  | abs _ ih => exact .abs ih
  | erase h _ => exact .erase (fun u => h ((solPass _).mp u)) (by simp)
  | app e _ ih ij =>
    cases e with
    | erase h _ => exact .erase (fun u => h ((solPass _).mp u).left) (by simp)
    | var => exact .app ih ij
    | app => exact .app ih ij
    | abs =>
      cases ih with
      | abs p => exact p.plug ij
      | erase h _ =>
        apply Shape.erase
        · intro u
          apply h
          apply Sol.fwd _ (passRed _)
          exact ((solPass _).mp u).left
        · simp

theorem passesApprox (e : Approx a b) (n) : Approx (passes n a) (passes n b) := by
  induction n generalizing a b with
  | zero => exact e
  | succ n ih => exact ih (passApprox e)

private theorem passesMono (p : Red a b) (n) : Red (passes n a) (passes n b) := by
  induction p with
  | refl => exact .refl _
  | step s _ ih => exact .step (passPar s n) ih

theorem passesSum (n k a) : passes (n + k) a = passes n (passes k a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact ih (pass a)

/-- A copy of the interval connects any stage to the stage c passes
    later. The same c works at every stage, even if the top is
    reduced further. -/
theorem repeatInterval (u : Red a x) (v : Red b y)
    (e : Approx x y) (d : Approx y z) (budget : Red z (passes c a))
    (n) {w} (h : Red (passes (n+c) a) w) :
    ∃ i j, Red (passes n a) i ∧ Red (passes n b) j ∧ Approx i j ∧ Approx j w := by
  rw [passesSum] at h
  obtain ⟨j,r,t⟩ := followRight (passesApprox d n) ((passesMono budget n).trans h)
  obtain ⟨i,s,g⟩ := followRight (passesApprox e n) r
  exact ⟨i,j,(passesMono u n).trans s,(passesMono v n).trans r,g,t⟩

private theorem repeatDown (u : Red a x) (v : Red b y)
    (e : Approx x y) (d : Approx y z) (budget : Red z (passes c a))
    (n) {w} (h : Red (passes ((n+1)*c) a) w) :
    ∃ j, Red b j ∧ Approx j w ∧ Alternates (2*n+1) j w := by
  induction n generalizing w with
  | zero =>
    rw [Nat.succ_mul] at h
    obtain ⟨i,j,p,q,l,r⟩ := repeatInterval u v e d budget _ h
    have iw := ((passesRed _ _).trans p).eqH.symm.trans ((passesRed _ _).trans h).eqH
    exact ⟨j,(passesRed _ _).trans q,r,i,l,iw,trivial⟩
  | succ n ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨i,j,p,q,l,r⟩ := repeatInterval u v e d budget _ h
    obtain ⟨k,s,t,o⟩ := ih p
    have iw := ((passesRed _ _).trans p).eqH.symm.trans ((passesRed _ _).trans h).eqH
    have bj := (passesRed _ _).trans q
    rw [Nat.mul_succ]
    exact ⟨j,bj,r,i,l,iw,k,t,s.eqH.symm.trans bj.eqH,o⟩

/-- A finite budget on the upper end forces at least two extra
    live nodes in a single pending component per repetition. -/
theorem intervalRate (u : Red a x) (v : Red b y)
    (e : Approx x y) (d : Approx y z) (budget : Red z (passes c a)) (ne : ¬ H a b)
    (n) {w} (h : Red (passes (n*c) a) w) : 2*n ≤ pendingSize w := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨j,r,t,k⟩ := repeatDown u v e d budget n h
    have aw := (passesRed _ _).trans h
    have l : Below w j :=
      (Below.congr (u.eqH.symm.trans aw.eqH) (v.eqH.symm.trans r.eqH)).mp
        (Directed.below ⟨_,_,.refl _,.refl _,e⟩)
    rw [Nat.mul_succ]
    exact k.pending t l (fun eq => ne (aw.eqH.trans (eq.symm.trans r.eqH.symm)))

/-- An equivalent test with one canonical target. Only a single
    β-reduction from the last term has to be supplied. -/
theorem passCriterion : AntisymmetricH ↔
    ∀ x y z c, Closed x → Closed y → Closed z →
      Approx x y → Approx y z → Red z (passes c x) → H x y := by
  constructor
  · intro h x y z c _ _ _ e d p
    exact intervalCriterion.mp h x y z e d ((passesRed x c).eqH.trans p.eqH.symm)
  · intro h
    apply betaCriterion.mpr
    intro a x y z w ca cy u v s t e d
    obtain ⟨c,k⟩ := s.cofinal
    exact h x y z c (u.bdd ca) cy (v.bdd ca) e d (t.trans k)

/-- At least linear growth in the number of complete developments.
    The constant may depend on the two terms, but not on n or w. -/
theorem pendingLinear (l : Below a b) (r : Below b a) (ne : ¬ H a b) :
    ∃ c, 0 < c ∧ ∀ n w, Red (passes (n*c) a) w → 2*n ≤ pendingSize w := by
  obtain ⟨_,_,_,u,v,t,e,d⟩ := sandwich l r
  obtain ⟨c,p⟩ := t.cofinal
  have budget := p.trans (passesMono (passRed a) c)
  exact ⟨c+1,Nat.zero_lt_succ _,fun n _ h => intervalRate u v e d budget ne n h⟩

theorem sublinearCriterion (l : Below a b) (r : Below b a) {t} (eq : H a t)
    (slow : ∀ c : Nat, 0 < c → ∃ n w, Red (passes (n*c) t) w ∧ pendingSize w < 2*n) :
    H a b := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨c,h,k⟩ := pendingLinear ((Below.eq eq.symm).trans l) (r.trans (.eq eq))
    (fun p => ne (eq.trans p))
  obtain ⟨n,w,g,d⟩ := slow c h
  exact Nat.not_lt_of_ge (k n w g) d

end RangeH.Marks
