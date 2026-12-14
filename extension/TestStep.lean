import extension.BinderTest

/- Local conditions ensuring that a contraction makes exactly the
   marks prescribed by a binder test. -/
namespace RangeH.Marks.Clock
open L Colour

namespace BinderTest
variable {G : BinderTest} {c w : Bool} {t u f a b : Tm}

/-- At a variable in operator position the inserted term must not be
    selected. Existing operator lambdas must retain their status. -/
def Clear (G : BinderTest) (s : Env) (w : Bool) : Tm → Prop
  | .v i => w = true → G.selects (s i) = false
  | .ap f a => G.Clear s true f ∧ G.Clear s false a
  | .lam b => (w = true → G.test b = G.test (sub (up s) b)) ∧ G.Clear (up s) false b

theorem testRen (G : BinderTest) (r s : Nat → Nat) (e : ∀ i, s (r i) = i) (t) :
    G.test (ren (inc r) t) = G.test t := by
  have go {t} (q) (h : G.test t = true) : G.test (ren (inc q) t) = true := by
    have m := G.subst (fun i => Tm.v (q i)) h
    have eq : up (fun i => Tm.v (q i)) = fun i => Tm.v (inc q i) := by
      funext i
      cases i <;> rfl
    rw [eq] at m
    rwa [← sub_id (ren _ _),sub_ren]
  have back (h : G.test (ren (inc r) t) = true) : G.test t = true := by
    have m := go s h
    have eq : (fun i => inc s (inc r i)) = id := by
      funext i
      cases i <;> simp [inc,e]
    rwa [ren_ren,eq,ren_id] at m
  cases h : G.test t with
  | true => exact go _ h
  | false => exact Bool.eq_false_iff.mpr (fun d => by rw [back d] at h; cases h)

theorem inkRen (G : BinderTest) (c w t) (r s : Nat → Nat) (e : ∀ i, s (r i) = i) :
    liftL r (G.ink c w t) = G.ink c w (ren r t) := by
  induction t generalizing r s w with
  | v => rfl
  | ap _ _ i j => simp only [ink,liftL,ren,i _ _ _ e,j _ _ _ e]
  | lam _ i =>
    have l : ∀ i, inc s (inc r i) = i := by intro i; cases i <;> simp [inc,e]
    simp only [ink,liftL,ren,G.testRen r s e,i _ _ _ l]

private theorem twice (c) : join (unit c) (unit c) = unit c := by cases c <;> rfl

theorem cover (G : BinderTest) (c t) : rise (unit c) (G.ink c false t) = G.ink c false t := by
  cases t <;> simp [rise,ink,cost,RedexTest.cost,twice]

theorem freeRoot (h : w = true → G.selects t = false) (c) :
    G.ink c false t = G.ink c w t := by
  cases w with
  | false => rfl
  | true =>
    specialize h rfl
    cases t <;> simp_all [selects,ink]

theorem Clear.fill (G : BinderTest) {s : Env} (h : G.Clear s w t) {r : MapL}
    (e : ∀ i, rise (unit c) (r i) = G.ink c false (s i)) :
    Clock.fill r (G.ink c w t) = G.ink c w (sub s t) := by
  induction t generalizing s w r with
  | v i => exact (e i).trans (freeRoot h c)
  | ap _ _ i j => simp only [ink,Clock.fill,sub,i h.1 e,j h.2 e]
  | lam b i =>
    have z : (w && G.test b) = (w && G.test (sub (up s) b)) := by
      cases w with
      | false => rfl
      | true => rw [h.1 rfl]
    simp only [ink,Clock.fill,sub,z]
    congr 1
    apply i h.2
    intro j
    cases j with
    | zero =>
      change v (join (unit c) zero) 0 = v (unit c) 0
      rw [joinComm,joinZero]
    | succ j =>
      change rise _ (liftL Nat.succ (r j)) = G.ink c false (wk (s j))
      rw [← liftRise,e]
      exact G.inkRen _ _ _ _ Nat.pred (fun _ => rfl)

theorem Exact.beta (h : G.test b = true) (k : G.Clear (push a Tm.v) false b)
    (d : w = true → G.selects (inst b a) = false) :
    G.Exact w (.ap (.lam b) a) (inst b a) := by
  intro c
  have j : tick c zero = unit c := by cases c <;> rfl
  have z : plug (G.ink c false b) (G.ink c false a) = G.ink c false (inst b a) := by
    apply Clear.fill G k
    intro i
    cases i with
    | zero => exact cover ..
    | succ i =>
      change v (join (unit c) zero) i = v (unit c) i
      rw [joinComm,joinZero]
  have g := P.beta (n := 1) (p := unit c) (r := zero) (c := c) (by decide)
    (P.refl _ (G.ink c false b)) (P.refl _ (G.ink c false a))
  rw [fire,j,twice,cover,z,cover,freeRoot d c] at g
  refine ⟨1,.step ?_ (.refl _)⟩
  simpa only [ink,h,Bool.and_true,cost,RedexTest.cost,if_true] using g

end BinderTest

end RangeH.Marks.Clock
