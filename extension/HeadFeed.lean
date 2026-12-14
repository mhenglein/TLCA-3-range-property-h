import extension.HeadBlock
import extension.ZeroLoss

/- An arbitrary contraction of (λx.x D₁ ... Dₘ) A, where m>0 and each
   Dᵢ is x or independent of x, against an unrestricted reduction. -/
namespace RangeH.Marks.Clock
open Colour Frontier

namespace RedexTest
open L

theorem cover (G : RedexTest) (c t) : rise (unit c) (G.ink c false t) = G.ink c false t := by
  have e : join (unit c) (unit c) = unit c := by cases c <;> rfl
  cases t <;> simp [rise,ink,cost,e]

theorem selectsRen (G : RedexTest) (r s : Nat → Nat) (e : ∀ i, s (r i) = i) (t a) :
    G.selects (ren r t) (ren r a) = G.selects t a := by
  have go {f x} (q) (h : G.selects f x = true) :
      G.selects (ren q f) (ren q x) = true := by
    rw [← sub_id (ren _ f),sub_ren,← sub_id (ren _ x),sub_ren]
    exact G.selectsSub _ h
  apply Bool.eq_iff_iff.mpr
  refine ⟨?_,go r⟩
  intro h
  have k := go s h
  have l : (fun i => s (r i)) = id := funext e
  rwa [ren_ren,ren_ren,l,ren_id,ren_id] at k

theorem inkRen (G : RedexTest) (c w t) (r s : Nat → Nat) (e : ∀ i, s (r i) = i) :
    liftL r (G.ink c w t) = G.ink c w (ren r t) := by
  induction t generalizing r s w with
  | v => rfl
  | ap _ _ i j => simp only [ink,liftL,ren,G.selectsRen r s e,i _ _ _ e,j _ _ _ e]
  | lam _ i =>
    have l : ∀ i, inc s (inc r i) = i := by intro i; cases i <;> simp [inc,e]
    simp only [ink,liftL,ren,i _ _ _ l]

theorem plugFixed (G : RedexTest) (c w t x) :
    plug (G.ink c w (wk t)) x = G.ink c w t := by
  rw [← G.inkRen _ _ _ Nat.succ Nat.pred (fun _ => rfl),plug,fillLift]
  exact fillId _

theorem exactFire {G : RedexTest} {b a : Tm} (h : G.test b a = true)
    (e : ∀ c, plug (G.ink c false b) (G.ink c false a) = G.ink c false (inst b a))
    (j : ∀ c w, G.ink c false (inst b a) = G.ink c w (inst b a)) (w) :
    G.Exact w (.ap (.lam b) a) (inst b a) := by
  intro c
  have l : tick c zero = unit c := by cases c <;> rfl
  have z : join (unit c) (unit c) = unit c := by cases c <;> rfl
  have g := P.beta (n := 1) (p := unit c) (r := zero) (c := c) (by decide)
    (P.refl _ (G.ink c false b)) (P.refl _ (G.ink c false a))
  rw [fire,l,z,cover,e,cover,j c w] at g
  refine ⟨1,.step ?_ (.refl _)⟩
  simpa only [ink,selects,h,cost,if_true] using g

end RedexTest
open Tm

namespace HeadChain

inductive Arg : Tm → Prop where
  | self : Arg (v 0)
  | fixed (t : Tm) : Arg (wk t)

inductive Feed : Tm → Prop where
  | here {d} : Arg d → Feed (ap (v 0) d)
  | more {f a} : Feed f → Arg a → Feed (ap f a)

variable {a b d t u x y f : Tm} {n : Nat}

theorem Arg.fill (h : Arg t) (G : RedexTest) (c a) :
    plug (G.ink c false t) (G.ink c false a) = G.ink c false (inst t a) := by
  cases h with
  | self => exact G.cover c a
  | fixed => rw [inst_wk]; exact G.plugFixed ..

theorem Feed.first (h : Feed b) : ∃ d, First b d := by
  induction h with
  | here => exact ⟨_,.here _⟩
  | more _ _ i =>
    obtain ⟨_,k⟩ := i
    exact ⟨_,.more k⟩

theorem Feed.blocks (h : Feed b) (a) : ∃ f t, inst b (lam a) = ap f t ∧ Block f := by
  induction h with
  | here => exact ⟨_,_,rfl,.lam _⟩
  | more _ _ i =>
    obtain ⟨_,_,l,k⟩ := i
    exact ⟨_,_,rfl,show Block (inst _ _) from l.symm ▸ k.more⟩


theorem Feed.fill (h : Feed b) (l : First b d) (r : ¬ Runs n (lam a) (inst d (lam a))) (c) :
    plug ((test n).ink c false b) ((test n).ink c false (lam a)) =
      (test n).ink c false (inst b (lam a)) := by
  have e : (test n).selects (lam a) (inst d (lam a)) = false :=
    Bool.eq_false_iff.mpr (fun h => r (checkSpec.mp h))
  have app {p f g x y t} (l : plug f t = g) (q : plug x t = y) :
      plug (L.ap p f x) t = L.ap p g y := by
    cases l; cases q; rfl
  clear r
  induction h with
  | here t =>
    have z := l.unique (.here _)
    subst d
    simp only [RedexTest.ink,inst,sub,push] at e ⊢
    rw [e]
    exact app (f := .v (unit c) 0) ((test n).cover c (lam a)) (t.fill (test n) c (lam a))
  | @more f t h w i =>
    obtain ⟨_,j⟩ := h.first
    cases l.unique (.more j)
    have k := i j
    have g : (test n).selects f t = false := by cases h <;> rfl
    have z : (test n).selects (inst f (lam a)) (inst t (lam a)) = false := by
      obtain ⟨_,_,d,_⟩ := h.blocks a
      rw [d]
      rfl
    simp only [RedexTest.ink,inst,sub,g]
    rw [z]
    exact app k (w.fill (test n) c (lam a))

theorem Feed.exact (h : Feed b) (s : Sol (ap (lam b) (lam a))) (C : Context) :
    ∃ n, (test n).Exact false (C.atTerm (ap (lam b) (lam a))) (C.atTerm (inst b (lam a))) := by
  obtain ⟨d,l⟩ := h.first
  obtain ⟨n,g,k⟩ := last s
  obtain ⟨_,_,e,v⟩ := h.blocks a
  have p : Like (ap (lam b) (lam a)) (inst b (lam a)) := by
    rw [e]
    exact .hide (.lam _) v
  refine ⟨n,likeExact p C (RedexTest.exactFire (checkSpec.mpr g) ?_ ?_) false⟩
  · exact h.fill l (fun m => k (.next l m))
  intro c w
  rw [e]
  rfl

end HeadChain


/-- The second reduction may make arbitrarily many nested changes. -/
theorem feedAgreement {x y u v : Tm} {p : Contraction}
    (h : HeadChain.Feed p.body) (l : Approx x y) (i : Red x u) (j : Red y v) (r : Approx v u)
    (e : (x = p.start ∧ u = p.finish) ∨ (y = p.start ∧ v = p.finish)) :
    Sync x y ∧ Sync v u := by
  apply Classical.byContradiction
  intro w
  have d : Disagree x y u v := ⟨l,i,j,r,w⟩
  obtain ⟨a,g,_⟩ := d.single e
  have s := (d.one e).live.1
  rw [g] at s
  obtain ⟨n,k⟩ := h.exact s p.ctx
  rw [← g] at k
  apply w
  apply RedexTest.agree (HeadChain.testEven n) l i j r
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl k
  exact .inr k

/-- In particular this covers the self-application redex, even when
    the argument or its copies contain redexes of the same form. -/
theorem deltaAgreement {x y u v a : Tm} {C : Context}
    (l : Approx x y) (i : Red x u) (j : Red y v) (r : Approx v u)
    (e : (x = C.atTerm (ap delta a) ∧ u = C.atTerm (ap a a)) ∨
      (y = C.atTerm (ap delta a) ∧ v = C.atTerm (ap a a))) :
    Sync x y ∧ Sync v u :=
  feedAgreement (p := ⟨C,ap (Tm.v 0) (Tm.v 0),a⟩) (.here .self) l i j r e

end RangeH.Marks.Clock
