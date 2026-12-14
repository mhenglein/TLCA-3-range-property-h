import extension.PrefixTest

/- A test that follows the binder through a head normal form.
   Count both the remaining lambdas and the operands of its head. -/
namespace RangeH.Marks.Clock
open Tm

namespace HeadTest

def spineAt (i : Nat) : Nat → Tm → Bool
  | 0, v j => decide (i = j)
  | m+1, ap f _ => spineAt i m f
  | _, _ => false

def face : Nat → Nat → Nat → Tm → Bool
  | 0, i, m, t => spineAt i m t
  | k+1, i, m, lam t => face k i m t
  | _+1, _, _, _ => false

variable {t u f g a b : Tm} {s : Env} {i j k m : Nat}

theorem spineStep (h : Par t u) (e : spineAt i m t = true) : spineAt i m u = true := by
  induction h generalizing m with
  | var => exact e
  | lam => cases m <;> cases e
  | ap _ _ l _ =>
    cases m with
    | zero => cases e
    | succ => exact l e
  | beta =>
    cases m with
    | zero => cases e
    | succ m => cases m <;> cases e

theorem faceStep (h : Par t u) (e : face k i m t = true) : face k i m u = true := by
  induction k generalizing t u with
  | zero => exact spineStep h e
  | succ _ l =>
    cases h with
    | lam h => exact l h e
    | var | ap | beta => cases e

theorem spineLive (h : Approx t u) (d : Sol t) (i m) : spineAt i m t = spineAt i m u := by
  induction h generalizing m with
  | var => rfl
  | abs => cases m <;> rfl
  | app _ _ l _ => cases m with
    | zero => rfl
    | succ => exact l d.left _
  | erase h => exact (h d).elim

theorem faceLive (h : Approx t u) (d : Sol t) (k i m) : face k i m t = face k i m u := by
  induction k generalizing t u with
  | zero => exact spineLive h d i m
  | succ _ ih =>
    cases h with
    | abs h => cases d with | under d => exact ih h d
    | var | app => rfl
    | erase h => exact (h d).elim

theorem spineRen {r} (h : ∀ n, decide (j = r n) = decide (i = n)) (t m) :
    spineAt j m (ren r t) = spineAt i m t := by
  induction t generalizing m <;> cases m <;> simp_all [spineAt,ren]

theorem faceRen {r} (h : ∀ n, decide (j = r n) = decide (i = n)) (t k m) :
    face k (k+j) m (ren r t) = face k (k+i) m t := by
  induction k generalizing i j r t with
  | zero => simpa only [Nat.zero_add,face] using spineRen h t m
  | succ k ih =>
    have e : ∀ n, decide (j+1 = inc r n) = decide (i+1 = n) := by
      intro n
      cases n with
      | zero => rfl
      | succ n => simpa only [inc,Nat.succ.injEq] using h n
    cases t with
    | v | ap => rfl
    | lam b =>
      simp only [face,ren,show k+1+j = k+(j+1) by omega,show k+1+i = k+(i+1) by omega]
      exact ih e _

theorem noFace {r : Nat → Nat} (h : ∀ n, j ≠ r n) (t k m) :
    face k (k+j) m (ren r t) = false := by
  induction k generalizing j r t with
  | zero =>
    simp only [face,Nat.zero_add]
    induction t generalizing m <;> cases m <;> simp_all [spineAt,ren]
  | succ k ih =>
    have e : ∀ n, j+1 ≠ inc r n := by
      intro n
      cases n <;> simp [inc,h]
    cases t with
    | v | ap => rfl
    | lam b =>
      simp only [face,ren,show k+1+j = k+(j+1) by omega]
      exact ih e _

def Retains (s : Env) (i : Nat) :=
  s i = v i ∧ ∀ j, i ≠ j → ∀ k m, face k (k+i) m (s j) = false

theorem fresh (s) : Retains (up s) 0 := by
  refine ⟨rfl,?_⟩
  intro j e k m
  cases j with
  | zero => exact (e rfl).elim
  | succ j => exact noFace (r := Nat.succ) (j := 0) (by simp) (s j) k m

theorem Retains.up (h : Retains s i) : Retains (RangeH.up s) (i+1) := by
  refine ⟨?_,?_⟩
  · simp [RangeH.up,push,wk,h.1,ren]
  intro j e k m
  cases j with
  | zero =>
    cases k <;> cases m <;> simp [RangeH.up,push,face,spineAt]
  | succ j =>
    have l : ∀ n, decide (i+1 = n.succ) = decide (i = n) := by simp
    exact (faceRen (r := Nat.succ) l (s j) k m).trans (h.2 j (by omega) _ _)

theorem Retains.spine (h : Retains s i) (m t) : spineAt i m (sub s t) = spineAt i m t := by
  induction t generalizing m with
  | v j =>
    by_cases e : i = j
    · subst j
      rw [sub,h.1]
    have z : spineAt i m (s j) = false := by
      simpa only [Nat.zero_add,face] using h.2 j e 0 m
    rw [sub,z]
    cases m <;> simp [spineAt,e]
  | ap _ _ l _ => cases m with
    | zero => rfl
    | succ m => exact l m
  | lam => cases m <;> rfl

theorem Retains.faceSub (h : Retains s i) (k m t) :
    face k (k+i) m (sub s t) = face k (k+i) m t := by
  induction k generalizing s i t with
  | zero => simpa only [face,Nat.zero_add] using h.spine m t
  | succ k ih =>
    cases t with
    | v j =>
      rw [sub]
      by_cases e : i = j
      · subst j
        rw [h.1]
      exact h.2 _ e _ _
    | ap => rfl
    | lam b =>
      simp only [sub,face,show k+1+i = k+(i+1) by omega]
      exact ih h.up b

/-- The operator has shape λx.λy₁…yₖ.x A₁ … Aₘ. -/
def own (k m : Nat) : BinderTest where
  test := face k k m
  step h e := faceStep h e
  subst s e := ((fresh s).faceSub k m _).trans e

theorem ownEven (k m) : (own k m).Even := fun _ _ h d => faceLive h d _ _ _

theorem clear (h : ∀ j, (own k m).selects (s j) = false) (w t) :
    (own k m).Clear s w t := by
  induction t generalizing w s with
  | v i => exact fun _ => h i
  | ap _ _ l r => exact ⟨l h _,r h _⟩
  | lam b i =>
    refine ⟨fun _ => ((fresh s).faceSub k m b).symm,i ?_ false⟩
    intro j
    cases j with
    | zero => rfl
    | succ j =>
      specialize h j
      change (own k m).selects (wk (s j)) = false
      generalize e : s j = t at h ⊢
      cases t with
      | v | ap => rfl
      | lam t =>
        change (own k m).test (ren (inc Nat.succ) t) = false
        rw [(own k m).testRen _ Nat.pred (fun _ => rfl)]
        exact h

def Same (k : Nat) (t u : Tm) :=
  ∀ d, d ≤ k → ∀ i m, face d i m t = face d i m u

theorem Same.abs (h : Same k t u) : Same k (lam t) (lam u) := by
  intro d e i m
  cases d with
  | zero => cases m <;> rfl
  | succ d => exact h d (by omega) i m

theorem Same.app (h : Same k t u) (a b) : Same k (ap t a) (ap u b) := by
  intro d _ i m
  cases d with
  | succ => rfl
  | zero =>
    cases m with
    | zero => rfl
    | succ => exact h 0 (Nat.zero_le _) _ _

theorem Same.ctx (h : Same k t u) (C : Context) : Same k (C.atTerm t) (C.atTerm u) := by
  induction C with
  | hole => exact h
  | abs _ i => exact i.abs
  | left _ _ i => exact i.app _ _
  | right _ _ => exact Same.app (fun _ _ _ _ => rfl) _ _

theorem Same.clear (h : Same k t u) (m w) (C : Context) : C.clear (own k m) w t u := by
  induction C generalizing w with
  | hole => trivial
  | abs c i => exact ⟨fun _ => h.ctx c k (Nat.le_refl _) _ _,i _⟩
  | left _ _ i => exact i _
  | right _ _ i => exact i _


theorem spineLength (e : spineAt i m t = true) : leading t = 0 := by
  cases t <;> cases m <;> first | rfl | cases e

theorem length (e : face k i m t = true) : leading t = k := by
  induction k generalizing t with
  | zero => exact spineLength e
  | succ _ ih =>
    cases t with
    | v | ap => cases e
    | lam => exact congrArg Nat.succ (ih e)

theorem result {G : BinderTest} (h : face k k m b = true) (e : G.selects (s 0) = false)
    (g : G = own k m) : G.selects (sub s b) = false := by
  subst G
  cases k with
  | zero =>
    cases b with
    | v =>
      cases m with
      | zero => simp only [face,spineAt,decide_eq_true_eq] at h; cases h; exact e
      | succ => cases h
    | ap => rfl
    | lam => cases m <;> cases h
  | succ k =>
    cases b with
    | v | ap => cases h
    | lam b =>
      change face (k+1) (k+1) m (sub (up s) b) = false
      rw [(fresh s).faceSub (k+1) m b]
      apply Bool.eq_false_iff.mpr
      intro f
      have l := length f
      have j := length h
      rw [leading] at j
      omega

private theorem hides (h : spineAt i m t = true) (e : 0 < leading (s i)) (j n) :
    spineAt j n (sub s t) = false := by
  induction t generalizing m n with
  | v z =>
    cases m with
    | succ => cases h
    | zero =>
      simp only [spineAt,decide_eq_true_eq] at h
      subst z
      apply Bool.eq_false_iff.mpr
      intro k
      exact Nat.ne_of_gt e (spineLength k)
  | ap _ _ l _ =>
    cases m with
    | zero => cases h
    | succ =>
      cases n with
      | zero => rfl
      | succ => exact l h _
  | lam => cases m <;> cases h

theorem hidden {d} (h : face k (k+i) m t = true) (e : 0 < leading (s i))
    (a : d ≤ k) (j n) : face d j n (sub s t) = false := by
  induction k generalizing t s i d with
  | zero => cases Nat.eq_zero_of_le_zero a; rw [Nat.zero_add] at h; exact hides h e j n
  | succ k ih =>
    cases t with
    | v | ap => cases h
    | lam b =>
      cases d with
      | zero => cases n <;> rfl
      | succ d =>
        have z : 0 < leading (up s (i+1)) := by
          change 0 < leading (wk (s i))
          generalize s i = y at e ⊢
          cases y <;> simp_all [leading,wk,ren]
        rw [face,show k+1+i=k+(i+1) by omega] at h
        exact ih (d := d) h z (Nat.le_of_succ_le_succ a)

theorem same (h : face k k m b = true) (a' : 0 < leading a) :
    Same k (ap (lam b) a) (inst b a) := by
  intro d e i j
  rw [hidden h (s := push a Tm.v) (i := 0) a' e i j]
  · cases d with
    | succ => rfl
    | zero =>
      cases j with
      | zero => rfl
      | succ j => cases j <;> rfl


theorem exact {p : Contraction} (h : face k k m p.body = true)
    (l : 0 < leading p.arg) (r : (own k m).selects p.arg = false) :
    (own k m).Exact false p.start p.finish := by
  apply p.test h _ _ ((same h l).clear ..)
  · apply clear
    intro i
    cases i with
    | zero => exact r
    | succ => rfl
  exact fun _ => result h (s := push p.arg Tm.v) r rfl

end HeadTest


/-- If a single contraction is one side of a failed return, its argument
    starts with a lambda. Whenever its operator is headed by the variable
    it binds, the argument has the very same numbers of initial lambdas
    and arguments, and is also headed by its own first variable. -/
def MatchingHead (p : Contraction) :=
  ∃ a, p.arg = lam a ∧ ∀ k m, HeadTest.face k k m p.body = true →
    HeadTest.face k k m a = true

theorem Disagree.single {x y u v} {p : Contraction} (d : Disagree x y u v)
    (e : (x = p.start ∧ u = p.finish) ∨ (y = p.start ∧ v = p.finish)) :
    MatchingHead p := by
  obtain ⟨l,i,j,r,b⟩ := d
  have a : 0 < leading p.arg :=
    Nat.pos_of_ne_zero fun z => b (shortAgreement z l i j r e)
  have z : ∃ t, p.arg = lam t := by
    generalize p.arg = t at a ⊢
    cases t <;> simp_all [leading]
  obtain ⟨t,g⟩ := z
  refine ⟨_,g,?_⟩
  intro k m h
  apply Classical.byContradiction
  intro f
  have q : (HeadTest.own k m).selects p.arg = false := by
    rw [g]
    exact Bool.eq_false_iff.mpr f
  apply b
  apply BinderTest.agree (HeadTest.ownEven k m) l i j r
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (HeadTest.exact h a q)
  exact .inr (HeadTest.exact h a q)

end RangeH.Marks.Clock
