import extension.RedexTest

/- Tests that depend only on the operator. -/
namespace RangeH.Marks.Clock
open L Colour Frontier

/-- A test of an abstraction, applied to its body. An accepted binder
    remains accepted under reduction and under substitution from outside.
    The comparison hypotheses will be imposed separately. -/
structure BinderTest where
  test : Tm → Bool
  step : ∀ {t u}, Par t u → test t = true → test u = true
  subst : ∀ {t} s, test t = true → test (sub (up s) t) = true

namespace BinderTest
variable {G : BinderTest} {w : Bool} {t u f a b : Tm}

def selects (G : BinderTest) : Tm → Bool
  | .lam b => G.test b
  | _ => false

def redex (G : BinderTest) : RedexTest where
  test b _ := G.test b
  step h _ e := G.step h e
  subst s e := G.subst s e

def Even (G : BinderTest) := ∀ ⦃t u⦄, Approx t u → Sol t → G.test t = G.test u

theorem Even.redex (h : G.Even) : G.redex.Even := by
  intro _ _ _ _ l _ s
  exact h l (by cases s.left with | under k => exact k)

abbrev cost := RedexTest.cost

def ink (G : BinderTest) (c w : Bool) : Tm → L
  | .v i => v (unit c) i
  | .ap f a => ap (unit c) (ink G c true f) (ink G c false a)
  | .lam b => lam (cost c (w && G.test b)) c (ink G c false b)

@[simp] theorem rawInk (G : BinderTest) (c w t) : (G.ink c w t).raw = t := by
  induction t generalizing w <;> simp_all [ink,L.raw]

theorem asRedex (G : BinderTest) (c w t) :
    G.ink c w t = G.redex.ink c (w && G.selects t) t := by
  induction t generalizing w with
  | v => rfl
  | lam _ i => rw [ink,RedexTest.ink,i]; rfl
  | ap f a i j =>
    rw [ink,RedexTest.ink,i,j]
    simp only [Bool.true_and,Bool.false_and]
    cases f <;> rfl

/-- For each coordinate choice there is a labelled reduction to the
    freshly marked endpoint. Its rank bound may depend on the choice. -/
def Exact (G : BinderTest) (w : Bool) (t u : Tm) :=
  ∀ c, ∃ n, Flow n (G.ink c w t) (G.ink c w u)

theorem Exact.red (h : G.Exact w t u) : Red t u := by
  obtain ⟨_,d⟩ := h true
  simpa only [rawInk] using d.raw

theorem Exact.refl (G : BinderTest) (w t) : G.Exact w t t :=
  fun _ => ⟨0,.refl _⟩

theorem Exact.trans (p : G.Exact w t u) (q : G.Exact w u f) : G.Exact w t f :=
  fun c => RedexTest.movesTrans (p c) (q c)

theorem Exact.app (p : G.Exact true t u) (q : G.Exact false a b) :
    G.Exact w (.ap t a) (.ap u b) :=
  fun c => RedexTest.movesApp (p c) (q c) _

theorem Exact.abs (p : G.Exact false t u) (h : w = true → G.test t = G.test u) :
    G.Exact w (.lam t) (.lam u) := by
  intro c
  have e : (w && G.test t) = (w && G.test u) := by cases w <;> simp_all
  rw [ink,ink,e]
  exact RedexTest.movesAbs (p c) _ _

theorem Exact.transfer (h : G.Exact false t u) : G.redex.Exact false t u := by
  simpa only [Exact,RedexTest.Exact,asRedex,Bool.false_and] using h

/-- It suffices for either one of the two reductions to produce
    the prescribed marks. The other one has no restrictions. -/
theorem agree (e : G.Even) (l : Approx t u) (p : Red t a) (q : Red u b) (k : Approx b a)
    (h : G.Exact false t a ∨ G.Exact false u b) :
    Sync t u ∧ Sync b a := by
  exact RedexTest.agree e.redex l p q k (h.imp Exact.transfer Exact.transfer)

end BinderTest

end RangeH.Marks.Clock
