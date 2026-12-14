import extension.Rate
import extension.HeadClocks

/- Combine structural erasures. The terms that agree with T after
   some number of simultaneous complete developments have a least
   pruning, up to two-sided erasure, among the prunings of T. -/
namespace RangeH.Marks
open Tm Frontier

variable {a b c x y z t : Tm}

/-- Keep exactly the live syntax shared by the inputs, up to paired
    unsolvables. This is a structural meet, with no range hypothesis. -/
def Common (x y z : Tm) := Approx z x ∧ Approx z y ∧ Joint x y z

theorem commonExists (p : Approx x t) (q : Approx y t) : ∃ z, Common x y z := by
  induction p generalizing y with
  | erase h _ => exact ⟨_,.refl _ _,.erase h (by simp),.left h⟩
  | var i =>
    cases q with
    | erase h _ => exact ⟨_,.erase h (by simp),.refl _ _,.right h⟩
    | var => exact ⟨_,.var _,.var _,.var _⟩
  | abs _ ih =>
    cases q with
    | erase h _ => exact ⟨_,.erase h (by simp),.refl _ _,.right h⟩
    | abs q =>
      obtain ⟨_,l,r,k⟩ := ih q
      exact ⟨_,.abs l,.abs r,.abs k⟩
  | app _ _ ih ik =>
    cases q with
    | erase h _ => exact ⟨_,.erase h (by simp),.refl _ _,.right h⟩
    | app q s =>
      obtain ⟨_,l,r,k⟩ := ih q
      obtain ⟨_,i,j,m⟩ := ik s
      exact ⟨_,.app l i,.app r j,.app k m⟩

/-- Any common pruning lies below the term supplied by Joint. -/
theorem jointLower (p : Approx t x) (q : Approx t y) (j : Joint x y z) : Approx t z := by
  induction j generalizing t with
  | left u => exact .erase (fun s => u (p.sol s)) (by simp)
  | right u => exact .erase (fun s => u (q.sol s)) (by simp)
  | var => exact p
  | abs _ ih =>
    cases p with
    | erase h _ => exact .erase h (by simp)
    | abs p =>
      cases q with
      | erase h _ => exact .erase h (by simp)
      | abs q => exact .abs (ih p q)
  | app _ _ ih ik =>
    cases p with
    | erase h _ => exact .erase h (by simp)
    | app p i =>
      cases q with
      | erase h _ => exact .erase h (by simp)
      | app q k => exact .app (ih p q) (ik i k)

private theorem jointPass (j : Joint x y z) : Joint (pass x) (pass y) (pass z) := by
  induction j with
  | left h => exact .left (fun u => h ((solPass _).mp u))
  | right h => exact .right (fun u => h ((solPass _).mp u))
  | var => exact .var _
  | abs _ ih => exact .abs ih
  | app h _ ih ik =>
    cases h with
    | left l => exact .left (fun u => l ((solPass _).mp u).left)
    | right l => exact .right (fun u => l ((solPass _).mp u).left)
    | var => exact .app ih ik
    | app => exact .app ih ik
    | abs =>
      cases ih with
      | abs k => exact k.plug ik
      | left l =>
        exact .left (fun u => l (((solPass _).mp u).left.fwd (passRed _)))
      | right l =>
        exact .right (fun u => l (((solPass _).mp u).left.fwd (passRed _)))

theorem jointPasses (j : Joint x y z) (n) :
    Joint (passes n x) (passes n y) (passes n z) := by
  induction n generalizing x y z with
  | zero => exact j
  | succ _ ih => exact ih (jointPass j)

theorem Common.passes (h : Common x y z) (n) :
    Common (RangeH.passes n x) (RangeH.passes n y) (RangeH.passes n z) :=
  ⟨passesApprox h.1 n,passesApprox h.2.1 n,jointPasses h.2.2 n⟩

def Sync (x y : Tm) := ∃ n, Twin (passes n x) (passes n y)

theorem reciprocal (p : Approx a b) (q : Approx b a) : Twin a b :=
  twinInterval p q (.refl _ _)

theorem twinPasses (e : Twin x y) (n) : Twin (passes n x) (passes n y) :=
  reciprocal (passesApprox (forgetTwin e) n) (passesApprox (forgetTwin e.flip) n)

theorem Sync.refl (x) : Sync x x := ⟨0,.refl _ _⟩

theorem Sync.symm (h : Sync x y) : Sync y x := by
  obtain ⟨n,p⟩ := h
  exact ⟨n,p.flip⟩

theorem Sync.trans (h : Sync x y) (k : Sync y z) : Sync x z := by
  obtain ⟨n,p⟩ := h
  obtain ⟨m,q⟩ := k
  refine ⟨m+n,?_⟩
  rw [passesSum,passesSum]
  have w := twinPasses q n
  rw [← passesSum,← passesSum,Nat.add_comm n m,passesSum,passesSum] at w
  exact (twinPasses p m).trans w

theorem Sync.eqH (h : Sync x y) : H x y := by
  obtain ⟨n,p⟩ := h
  exact (passesRed _ n).eqH.trans (p.eqH.trans (passesRed _ n).eqH.symm)

theorem Sync.interval (h : Sync x z) (p : Approx x y) (q : Approx y z) : Sync x y := by
  obtain ⟨n,e⟩ := h
  exact ⟨n,twinInterval (passesApprox p n) (passesApprox q n) e⟩

/-- If the first pruning agrees with the original after n complete
    developments, its erasures cost nothing in any other pruning
    of the same term, at that very stage n. -/
theorem commonStage (h : Common x y z) (p : Approx y t) {n}
    (e : Twin (passes n x) (passes n t)) : Twin (passes n z) (passes n y) := by
  have k := h.passes n
  exact reciprocal k.2.1
    (jointLower (approxTrans (passesApprox p n) (forgetTwin e.flip)) (.refl _ _) k.2.2)

theorem Common.sync (h : Common x y z) (p : Approx y t) (e : Sync x t) : Sync z y := by
  obtain ⟨n,e⟩ := e
  exact ⟨n,commonStage h p e⟩

theorem Common.eqH (h : Common x y z) (p : Approx y t) (e : Sync x t) (k : H y t) :
    H z t := (h.sync p e).eqH.trans k

/-- Least pruning that synchronizes with the given term. -/
def Support (x t : Tm) :=
  Approx x t ∧ Sync x t ∧ ∀ ⦃u⦄, Approx u t → Sync u t → Approx x u

theorem pruningMinimum {P : Tm → Prop} (h : P x) :
    ∃ y, Approx y x ∧ P y ∧ ∀ ⦃u⦄, Approx u y → P u → Twin u y := by
  have aux (n) (x) (k : liveSize x ≤ n) (h : P x) :
      ∃ y, Approx y x ∧ P y ∧ ∀ ⦃u⦄, Approx u y → P u → Twin u y := by
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      refine Classical.byContradiction fun bad => bad ⟨x,.refl _ _,h,?_⟩
      intro u d e
      rcases liveCompare d with lt|⟨_,j⟩
      · obtain ⟨v,l,q,f⟩ := ih _ (Nat.lt_of_lt_of_le lt k) u (Nat.le_refl _) e
        exact (bad ⟨v,approxTrans l d,q,f⟩).elim
      exact j
  exact aux _ x (Nat.le_refl _) h

theorem supportExists (t) : ∃ x, Support x t := by
  obtain ⟨x,p,h,k⟩ := pruningMinimum (P := fun x => Sync x t) (.refl t)
  refine ⟨x,p,h,?_⟩
  intro y d e
  obtain ⟨z,w⟩ := commonExists d p
  have m := k w.2.1 ((w.sync p e).trans h)
  exact approxTrans (forgetTwin m.flip) w.1

theorem Support.mono (k : Support x a) (l : Support y b) (p : Approx a b) : Approx x y := by
  obtain ⟨z,w⟩ := commonExists l.1 p
  exact approxTrans (k.2.2 w.2.1 (w.sync p l.2.1)) w.1

theorem Support.unique (h : Support x t) (k : Support y t) : Twin x y :=
  reciprocal (h.mono k (.refl _ _)) (k.mono h (.refl _ _))

theorem Support.test (k : Support x t) (p : Approx y t) : Sync y t ↔ Approx x y :=
  ⟨k.2.2 p,fun d => (k.2.1.interval d p).symm.trans k.2.1⟩

theorem Support.fixed (p : Support x t) : Support x x :=
  ⟨.refl _ _,.refl _,fun _ e k => p.2.2 (approxTrans e p.1) (k.trans p.2.1)⟩

theorem Support.minimal (p : Support x x) (d : Approx y x) (k : Sync y x) : Twin y x :=
  reciprocal d (p.2.2 d k)

/-- No pruning in the interval may be discarded by any number of
    simultaneous developments. The sources here may be open. -/
theorem supportCriterion : AntisymmetricH ↔
    ∀ x y z, Support x x → Support y y → Support z z →
      Approx x y → Approx y z → H x z → H x y := by
  constructor
  · exact fun h x y z _ _ _ => intervalCriterion.mp h x y z
  intro h
  apply intervalCriterion.mpr
  intro x y z i j k
  obtain ⟨u,p⟩ := supportExists x
  obtain ⟨v,q⟩ := supportExists y
  obtain ⟨w,r⟩ := supportExists z
  have a := p.2.1.eqH
  have b := q.2.1.eqH
  have c := r.2.1.eqH
  exact a.symm.trans ((h u v w p.fixed q.fixed r.fixed (p.mono q i) (q.mono r j)
    (a.trans (k.trans c.symm))).trans b)

end RangeH.Marks
