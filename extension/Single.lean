import extension.Creation
import extension.HeadFeed

/- A one-step test in either direction, including the fork with
   both reductions starting at the same term. -/
namespace RangeH.Marks.Clock
open Tm Frontier HeadTest

variable {t u x y v b : Tm} {p : Contraction} {k i : Nat}

theorem Persistent.openResult (h : Persistent p) : ¬ Closed (inst p.body p.arg) :=
  fun e => h.2.1 0 _ (.nil _) ⟨_,(e.weak _).symm⟩

theorem selectorBound (h : face k i 0 b = true) (l : i < k+1) : Bdd 1 b := by
  have claim {k i d : Nat} {t} (e : face k i 0 t = true) (w : i < k+d) : Bdd d t := by
    induction k generalizing d t with
    | zero =>
      cases t with
      | v =>
        simp [face,spineAt] at e
        subst_vars
        simp_all [Bdd]
      | ap | lam => cases e
    | succ k ih =>
      cases t with
      | v | ap => cases e
      | lam => exact ih (d := d+1) e (by omega)
  exact claim h l

theorem Disagree.noSelector (d : Disagree x y u v)
    (e : (x = p.start ∧ u = p.finish) ∨ (y = p.start ∧ v = p.finish)) :
    face k k 0 p.body = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨a,g,r⟩ := d.single e
  have l : Closed p.arg := by
    rw [g]
    exact selectorBound (r k 0 h) (Nat.lt_succ_self _)
  apply (d.one e).openResult
  apply (selectorBound h (Nat.lt_succ_self _)).mapSub
  intro i k
  cases i with
  | zero => exact l
  | succ => omega

/-- All the tests here concern the same one contraction. -/
theorem Disagree.singleNecessary (d : Disagree x y u v)
    (e : (x = p.start ∧ u = p.finish) ∨ (y = p.start ∧ v = p.finish)) :
    Persistent p ∧ Creates p ∧ MatchingHead p ∧ (¬ HeadChain.Feed p.body) ∧
      ∀ k, face k k 0 p.body = false := by
  refine ⟨d.one e,?_,d.single e,?_,fun _ => d.noSelector e⟩
  · obtain ⟨l,i,j,r,b⟩ := d
    apply Classical.byContradiction
    intro h
    apply b
    apply BinderTest.agree (tallEven 0) l i j r
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl (p.noCreation h)
    exact .inr (p.noCreation h)
  obtain ⟨l,i,j,r,b⟩ := d
  exact fun h => b (feedAgreement h l i j r e)

theorem intervalSingle (l : Red t u) (r : Red t v) (a : Approx v x) (b : Approx x u)
    (e : ¬ H v x) (s : t = p.start) (w : u = p.finish ∨ v = p.finish) :
    Persistent p ∧ Creates p ∧ MatchingHead p ∧ (¬ HeadChain.Feed p.body) ∧
      ∀ k, face k k 0 p.body = false :=
  Disagree.singleNecessary ⟨.refl _ _,l,r,approxTrans a b,fun d => e (d.2.interval a b).eqH⟩
    (w.imp (And.intro s) (And.intro s))

end RangeH.Marks.Clock
