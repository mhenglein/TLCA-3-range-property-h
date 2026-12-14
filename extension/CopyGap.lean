import extension.Transport

/- The boundary of lifting is exact for the Church-pair duplicator. -/
namespace RangeH.Marks
open Tm Guard Code

def duplicate (a : Tm) := ap (lam (box (v 0) (v 0))) a

variable {a b t p : Tm}

theorem duplicateRed (a) : Red (duplicate a) (box a a) := by
  refine (Red.beta _ _).trans ?_
  rw [inst,boxSub]; exact .refl _

private def part (t d a : Tm) := inst (sub (up (push t v)) a) d

private theorem runParts (x y t d) :
    Red (ap (ap (lam (raw x y)) t) d) (ap (ap d (part t d x)) (part t d y)) :=
  ((Red.beta _ _).ap (.refl _)).trans (Red.beta _ _)

private theorem partVar {d} (e : Approx a (v 1)) (s : Sol (part t d a)) :
    a = v 1 := by
  cases e with
  | erase h _ => exact (h (Sol.pull (Sol.pull s))).elim
  | var => rfl

/-- In a pruning before duplication, if both projections are
    solvable the two variable occurrences are intact. -/
theorem sharedShape (e : Approx p (duplicate t))
    (l : Sol (ap p (pick false))) (r : Sol (ap p (pick true))) :
    ∃ x, Approx x t ∧ p = duplicate x := by
  unfold duplicate box wk at e
  cases e with
  | erase u _ => exact (u l.left).elim
  | @app _ _ w _ h k =>
    have s := l.left.left
    cases h with
    | erase u _ => exact (u s).elim
    | abs h =>
      cases s with | under s =>
      cases h with
      | erase u _ => exact (u s).elim
      | abs h =>
        cases s with | under s =>
        cases h with
        | erase u _ => exact (u s).elim
        | @app _ _ y _ h q =>
          cases h with
          | erase u _ => exact (u (Sol.left s)).elim
          | @app _ _ x _ h i =>
            cases h with
            | erase u _ => exact (u (Sol.left (Sol.left s))).elim
            | var =>
              have a := (runParts x y w (pick false)).trans (chooseL _ _)
              have b := (runParts x y w (pick true)).trans (chooseR _ _)
              exact ⟨_,k,by rw [partVar i (l.fwd a),partVar q (r.fwd b)]; rfl⟩

theorem sharedPruning (e : Approx p (duplicate t))
    (l : Sol (ap p (pick false))) (r : Sol (ap p (pick true))) :
    ∃ x, Approx x t ∧ Red (ap p (pick false)) x ∧ Red (ap p (pick true)) x := by
  obtain ⟨x,k,rfl⟩ := sharedShape e l r
  exact ⟨x,k,((duplicateRed x).ap (.refl _)).trans (projL _ _),
    ((duplicateRed x).ap (.refl _)).trans (projR _ _)⟩

theorem boxApprox (e : Approx a b) (f : Approx t p) :
    Approx (box a t) (box b p) :=
  .abs (.app (.app (.var _) (e.mapRen Nat.succ)) (f.mapRen Nat.succ))

/-- The weakest demand of preserving just the H-classes of all
    prunings already forces the condition on duplicated arguments. -/
theorem necessaryForCopy (h : ∀ u, Approx u (box a a) →
    ∃ w, Approx w (duplicate a) ∧ H u w) : Indivisible a := by
  intro t e s
  obtain ⟨w,j,k⟩ := h (box t a) (boxApprox e (.refl _ _))
  have l := (projL t a).eqH.symm.trans (H.app k (.refl _))
  have r := (projR t a).eqH.symm.trans (H.app k (.refl _))
  obtain ⟨_,_,x,y⟩ := sharedPruning j (l.sol s) (r.sol (e.sol s))
  exact (l.trans x.eqH).trans (r.trans y.eqH).symm

theorem copyCriterion (a) : Liftable (box a a) (duplicate a) ↔ Indivisible a := by
  constructor
  · exact fun h => necessaryForCopy (fun _ e => h.prune e)
  intro h
  have k := Transport.expand (b := box (v 0) (v 0)) (.inr h)
  rw [inst,boxSub] at k
  exact ⟨_,k,.refl _ _⟩

private theorem twoParts : ¬ Indivisible (box ident ident) := by
  intro h
  have k := h (box bot ident)
    (boxApprox (.erase not_sol_bot (by simp)) (.refl _ _))
    (.under (.app (.app (.var 0 _))))
  exact H.neBot (((projL _ _).eqH.symm.trans (H.app k.symm (.refl _))).trans (projL _ _).eqH)

/-- A closed instance where lifting fails despite a single ordinary
    contraction relating the two terms. They are H-equal. -/
theorem copyGap : ∃ x y, Closed x ∧ Closed y ∧ Red x y ∧ ¬ Liftable y x := by
  let t := box ident ident
  have c : Closed t := boxBdd ci ci
  have d : Closed (duplicate t) :=
    ⟨boxBdd (a := v 0) (b := v 0) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _),c⟩
  exact ⟨duplicate t,box t t,d,boxBdd c c,duplicateRed t,
    fun h => twoParts ((copyCriterion t).mp h)⟩

end RangeH.Marks
