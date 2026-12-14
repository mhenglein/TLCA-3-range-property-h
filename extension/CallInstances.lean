import extension.ExposedBodies

/- Locate a redex of the original reduction, allowing outside
   substitution followed by reductions of its two components. -/
namespace RangeH.Marks.Clock
open Tm Frontier Rule

variable {t u f a k b x y z d w : Tm} {ps qs : List Contraction} {p : Contraction}

def InstanceOf (p : Contraction) (b a : Tm) :=
  ∃ s, Red (sub (up s) p.body) b ∧ Red (sub s p.arg) a

theorem InstanceOf.original (p : Contraction) : InstanceOf p p.body p.arg := by
  have j : up v = v := by funext i; cases i <;> rfl
  exact ⟨v,by rw [j,sub_id]; exact .refl _,by rw [sub_id]; exact .refl _⟩

theorem InstanceOf.subst (e : InstanceOf p b a) (s) :
    InstanceOf p (sub (up s) b) (sub s a) := by
  obtain ⟨r,i,j⟩ := e
  have h := i.mapSub (s := up s) (fun _ => Red.refl _)
  have l := j.mapSub (s := s) (fun _ => Red.refl _)
  rw [sub_sub] at h l
  have eq : (fun i => sub (up s) (up r i)) = up (fun i => sub s (r i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact sub_wk _ _
  rw [eq] at h
  exact ⟨_,h,l⟩

theorem InstanceOf.live (e : InstanceOf p b a) (h : Sol (ap (lam b) a)) :
    Sol (ap (lam p.body) p.arg) := by
  obtain ⟨s,i,j⟩ := e
  exact Sol.pull (s := s) (h.back (i.lam.ap j))

def generated (ps : List Contraction) : Rule where
  use b a := ∃ p ∈ ps, InstanceOf p b a
  step := by
    rintro _ _ _ _ ⟨p,h,s,i,j⟩ l r
    exact ⟨p,h,s,i.trans l.red,j.trans r.red⟩
  subst := by
    rintro _ _ ⟨p,h,e⟩ s
    exact ⟨p,h,e.subst s⟩

theorem Serial.generatedPath (h : Serial t ps u) : (generated ps).Path t u :=
  h.within fun p e => ⟨p,e,.original _⟩

def Hidden (b : Tm) :=
  b = v 0 ∨ ∃ f a k, b = ap f a ∧ Red f (lam k)

/-- At this solvable instance, the call count need not drop. -/
def ExceptionAt (p : Contraction) :=
  Sol (ap (lam p.body) p.arg) ∧ ¬ Exposed p.body p.arg ∧
    ∃ b a f d n, InstanceOf p b a ∧ Sol (ap (lam b) a) ∧
      Hidden b ∧ inst b a = ap f d ∧ Calls n (ap f d) ∧ ¬ Calls (n+1) (ap (lam b) a)

theorem InstanceOf.exceptional (e : InstanceOf p b a) (s : Sol (ap (lam b) a))
    (l : inst b a = ap f d) {n} (c : Calls n (ap f d)) (h : ¬ Calls (n+1) (ap (lam b) a)) :
    ExceptionAt p := by
  refine ⟨e.live s,?_,_,_,_,_,_,e,s,?_,l,c,h⟩
  · intro j
    obtain ⟨r,i,k⟩ := e
    have step {x y} (d : Red x y) : ∀ u, Exposed x u → Exposed y u := by
      induction d with
      | refl => exact fun _ v => v
      | step q _ ih => exact fun _ v => ih _ (v.step q (.refl _))
    have next {x y} (d : Red x y) : ∀ u, Exposed u x → Exposed u y := by
      induction d with
      | refl => exact fun _ v => v
      | step q _ ih => exact fun _ v => ih _ (v.step (.refl _) q)
    exact h (exposedDecreasing (next k _ (step i _ (j.subst r))) s l n c)
  cases b with
  | v i =>
    cases i with
    | zero => exact .inl rfl
    | succ => cases l
  | lam => cases l
  | ap k x =>
    by_cases z : Blocked k
    · rw [← l] at c
      exact (h (.more (.refl _) z c)).elim
    exact .inr ⟨_,_,Classical.byContradiction fun no => z fun m w => no ⟨m,rfl,w⟩⟩

theorem generatedDecreasing (l : ∀ p ∈ ps, ¬ ExceptionAt p) : (generated ps).Decreasing := by
  rintro b a ⟨p,r,e⟩ s f d u n c
  exact Classical.byContradiction fun no => l p r (e.exceptional s u c no)

/-- At least one of the two lists has an exception, for every
    serialization of both reductions. -/
theorem Disagree.exception (e : Disagree x y t u) (i : Serial x ps t) (j : Serial y qs u) :
    (∃ p ∈ ps, ExceptionAt p) ∨ (∃ p ∈ qs, ExceptionAt p) := by
  obtain ⟨l,_,_,r,b⟩ := e
  apply Classical.byContradiction
  intro h
  exact b (falling l i.generatedPath j.generatedPath r
    (generatedDecreasing fun p d k => h (.inl ⟨p,d,k⟩))
    (generatedDecreasing fun p d k => h (.inr ⟨p,d,k⟩)))

end RangeH.Marks.Clock
