import extension.Selected
import extension.OneRedex

/- A closed beta-normal operator can be tested in either direction.
   In the downwards direction it is essential to allow prunings. -/
namespace RangeH.Marks.Clock
open Tm Frontier OneRedex

namespace NormalTest
variable {x y f a b t u : Tm} {G : BinderTest} {w : Bool} {s : Env} {n : Nat}

theorem hnf (h : Normal t) : Hnf t := by
  induction h with
  | var => exact .neu (.var _)
  | abs _ i => exact .abs i
  | app n => exact .neu (.app n)

theorem fixed (h : Normal t) (l : Par t u) : t = u := by
  induction h generalizing u with
  | var => cases l; rfl
  | abs _ i => cases l with | lam l => rw [i l]
  | app e _ _ i j =>
    cases l with
    | ap l r => rw [i l,j r]
    | beta => cases e

theorem full (h : Normal t) (l : Approx t u) : t = u := by
  induction h generalizing u with
  | var =>
    cases l with
    | var => rfl
    | erase e => exact (e (.var _ _)).elim
  | abs k i =>
    cases l with
    | abs l => rw [i l]
    | erase e => exact (e (.under (hnf k).sol)).elim
  | app e _ _ i j =>
    cases l with
    | app l r => rw [i l,j r]
    | erase d => exact (d (Hnf.neu (.app e)).sol).elim

theorem pruned (h : Normal b) (l : Approx t b) (r : Par t u) : Twin t u := by
  have dead {t u} (e : ¬ Sol t) (p : Par t u) : Twin t u :=
    .erase e (fun _ g => e (g.back p.red))
  induction h generalizing t u with
  | var =>
    cases l with
    | var => cases r; exact .var _
    | erase e => exact dead e r
  | abs _ i =>
    cases l with
    | abs l => cases r with | lam r => exact .abs (i l r)
    | erase e => exact dead e r
  | app k _ _ i j =>
    cases l with
    | erase e => exact dead e r
    | app l p =>
      cases r with
      | ap r q => exact .app (i l r) (j p q)
      | beta e d =>
        cases l with
        | abs => cases k
        | erase g => exact dead (fun s => g s.left) (.beta e d)

theorem closePruning (h : Approx t u) (l : Bdd n u) : ∃ v, Twin t v ∧ Bdd n v := by
  induction h generalizing n with
  | var => exact ⟨_,.var _,l⟩
  | erase e => exact ⟨bot,.erase e (fun _ => not_sol_bot),Code.embed co _⟩
  | abs _ i =>
    obtain ⟨_,q,c⟩ := i (n := n+1) l
    exact ⟨_,.abs q,c⟩
  | app _ _ i j =>
    obtain ⟨_,q,c⟩ := i l.1
    obtain ⟨_,r,d⟩ := j l.2
    exact ⟨_,.app q r,c,d⟩

theorem clear (h : Normal t) (e : ∀ i, G.selects (s i) = false)
    (k : w = true → Neutral t) : G.Clear s w t := by
  induction h generalizing s w with
  | var i => exact fun _ => e i
  | app n _ _ i j => exact ⟨i e (fun _ => n),j e (by simp)⟩
  | abs _ i =>
    refine ⟨fun d => (by cases (k d)),i ?_ (by simp)⟩
    intro j
    cases j with
    | zero => rfl
    | succ j =>
      have q := e j
      change G.selects (wk (s j)) = false
      generalize s j = r at q ⊢
      cases r with
      | v | ap => rfl
      | lam t =>
        change G.test (ren (inc Nat.succ) t) = false
        rw [G.testRen _ Nat.pred (fun _ => rfl)]
        exact q

/-- For a change in the lower term insist on the given body.
    For a change in the upper term also allow its prunings. -/
def Near (w : Bool) (b t : Tm) := if w then Approx t b else b = t

theorem Near.below (h : Near w b t) : Approx t b := by
  cases w with
  | true => exact h
  | false =>
    change b = t at h
    cases h
    exact .refl _ _

theorem Near.step (h : Near w b t) (d : Normal b) (p : Par t u) : Near w b u := by
  cases w with
  | true =>
    obtain ⟨_,r,k⟩ := copyLeft h.below p
    rw [← fixed d r] at k
    exact k
  | false =>
    change b = t at h
    cases h
    exact fixed d p

theorem Near.subst (h : Near w b t) (c : Bdd 1 b) (s) : Near w b (sub (up s) t) := by
  have k : sub (up s) b = b := c.fix (by
    intro i e
    have : i = 0 := by omega
    subst i
    rfl)
  cases w with
  | true =>
    have z := h.below.mapSub (fun i => Shape.refl false (up s i))
    rw [k] at z
    exact z
  | false =>
    change b = t at h
    cases h
    exact k.symm

noncomputable def test (w : Bool) (d : Normal b) (c : Bdd 1 b) : BinderTest := by
  classical
  exact {
    test := fun t => decide (Near w b t)
    step := fun h e => decide_eq_true (Near.step (of_decide_eq_true e) d h)
    subst := fun s e => decide_eq_true (Near.subst (of_decide_eq_true e) c s) }

theorem testSpec (w : Bool) (d : Normal b) (c : Bdd 1 b) (t) :
    (test w d c).test t = true ↔ Near w b t := by simp [test]

theorem selected (w : Bool) (d : Normal b) (c : Bdd 1 b) :
    (test w d c).test b = true := by
  apply (testSpec ..).mpr
  cases w with
  | false => rfl
  | true => exact Shape.refl _ _

theorem settled (w : Bool) (d : Normal b) (c : Bdd 1 b) :
    (test w d c).Settled :=
  fun _ _ e p => pruned d ((testSpec ..).mp e).below p

theorem preserved (w : Bool) (d : Normal b) (c : Bdd 1 b) :
    (test w d c).redex.Preserved w := by
  intro t u a f l _ _
  change RedexTest.Order w ((test w d c).test t) ((test w d c).test u)
  cases w with
  | false =>
    intro h
    have eq : b = t := (testSpec ..).mp h
    cases eq
    apply (testSpec ..).mpr
    exact full d l
  | true =>
    intro h
    apply (testSpec ..).mpr
    exact approxTrans l ((testSpec ..).mp h).below

theorem resultLength {s : Env} {k} (h : HeadTest.face (leading t) (leading t+k) 0 t = false)
    (l : ∀ i, i ≠ k → leading (s i) = 0) :
    leading (sub s t) = leading t := by
  induction t generalizing k s with
  | v i =>
    apply l
    intro z
    cases z
    simp [leading,HeadTest.face,HeadTest.spineAt] at h
  | ap => rfl
  | lam t i =>
    rw [sub,leading,leading]
    refine congrArg Nat.succ (i (k := k+1) ?_ ?_)
    · rw [leading,HeadTest.face,show leading t+1+k = leading t+(k+1) by omega] at h
      exact h
    intro j e
    cases j with
    | zero => rfl
    | succ j =>
      have g := l j (by omega)
      change leading (wk (s j)) = 0
      generalize s j = a at g ⊢
      cases a <;> simp_all [leading,wk,ren]


variable {p : Contraction} {v : Tm}

theorem exact (k : Disagree x y u v)
    (e : (x = p.start ∧ u = p.finish) ∨ (y = p.start ∧ v = p.finish))
    (w : Bool) (d : Normal p.body) (c : Bdd 1 p.body) :
    (test w d c).Exact false p.start p.finish := by
  let G := test w d c
  have reject : G.selects p.arg = false := by
    obtain ⟨a,g,_⟩ := k.single e
    rw [g]
    apply Bool.eq_false_iff.mpr
    intro l
    have t : Approx (lam a) (lam p.body) := .abs ((testSpec w d c a).mp l).below
    rw [← g] at t
    obtain ⟨_,z,h⟩ := closePruning t (n := 0) c
    exact k.argOpen e c z h
  have len : leading (inst p.body p.arg) = leading p.body := by
    refine resultLength (k := 0) (k.noSelector e) ?_
    intro i h
    cases i with
    | zero => exact (h rfl).elim
    | succ => rfl
  apply p.test (selected w d c) _ _ (k.clear e (settled w d c))
  · apply clear d _ (by simp)
    intro i
    cases i with
    | zero => exact reject
    | succ => rfl
  intro _
  have s := (k.one e).live.2
  generalize inst p.body p.arg = r at len s ⊢
  cases r with
  | v | ap => rfl
  | lam t =>
    apply Bool.eq_false_iff.mpr
    intro l
    have a := leadingLive (Shape.abs ((testSpec w d c t).mp l).below) s
    rw [leading,leading] at a
    rw [leading] at len
    omega

end NormalTest


/-- The argument may contain free variables bound by the context.
    No restrictions are placed on the opposite reduction. -/
theorem normalAgreement {x y u v : Tm} {p : Contraction}
    (d : OneRedex.Normal (lam p.body)) (c : Closed (lam p.body))
    (l : Approx x y) (i : Red x u) (j : Red y v) (r : Approx v u)
    (e : (x = p.start ∧ u = p.finish) ∨ (y = p.start ∧ v = p.finish)) :
    Sync x y ∧ Sync v u := by
  apply Classical.byContradiction
  intro b
  have k : Disagree x y u v := ⟨l,i,j,r,b⟩
  cases d with | abs d =>
  apply b
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact RedexTest.agreeUp (NormalTest.preserved false d c) l
      (NormalTest.exact k (.inl ⟨rfl,rfl⟩) false d c).transfer j r
  exact RedexTest.agreeDown (NormalTest.preserved true d c) l i
    (NormalTest.exact k (.inr ⟨rfl,rfl⟩) true d c).transfer r

theorem normalInterval {t u v a b f : Tm} {C : Context}
    (d : OneRedex.Normal (lam b)) (c : Closed (lam b))
    (p : Red t u) (q : Red t v) (l : Approx v f) (r : Approx f u)
    (s : t = C.atTerm (ap (lam b) a))
    (e : u = C.atTerm (inst b a) ∨ v = C.atTerm (inst b a)) : H v f :=
  ((normalAgreement (p := ⟨C,b,a⟩) d c (.refl _ _) p q (approxTrans l r)
    (e.imp (And.intro s) (And.intro s))).2.interval l r).eqH

end RangeH.Marks.Clock
