import extension.PrefixTest

/- An entire reduction which creates no new redexes, even temporarily,
   is exact for the test selecting every operator lambda. -/
namespace RangeH.Marks.Clock
open Tm Frontier

def applied (i : Nat) : Tm → Prop
  | v _ => False
  | lam t => applied (i+1) t
  | ap f a => f = v i ∨ applied i f ∨ applied i a

/-- A copied argument becomes an operator, or the result becomes
    the operator of the immediately surrounding application. -/
def Creates (p : Contraction) :=
  (0 < leading p.arg ∧ applied 0 p.body) ∨
  (p.ctx.operator false = true ∧ 0 < leading (inst p.body p.arg))

variable {p : Contraction} {t u v x y : Tm} {ps qs : List Contraction}

private theorem noLambda {a : Tm} (h : ¬ 0 < leading a) : (tall 0).selects a = false := by
  cases a with
  | v | ap => rfl
  | lam => exact (h (Nat.zero_lt_succ _)).elim

private theorem unused {s : Env} {i : Nat} (h : ∀ j, j ≠ i → leading (s j) = 0)
    (g : ¬ applied i t) {w} (l : w = true → t ≠ Tm.v i) : (tall 0).Clear s w t := by
  induction t generalizing i s w with
  | v j =>
    intro e
    apply noLambda
    rw [h j (fun a => l e (congrArg Tm.v a))]
    exact Nat.lt_irrefl _
  | ap f a k r =>
    exact ⟨k h (fun e => g (.inr (.inl e))) (fun _ e => g (.inl e)),
      r h (fun e => g (.inr (.inr e))) (by simp)⟩
  | lam t k =>
    refine ⟨by simp [tall],k (i := i+1) ?_ g (by simp)⟩
    intro j e
    cases j with
    | zero => rfl
    | succ j =>
      have d := h j (by omega)
      change leading (wk (s j)) = 0
      generalize s j = x at d ⊢
      cases x <;> simp_all [leading,wk,ren]

theorem Contraction.noCreation (h : ¬ Creates p) : (tall 0).Exact false p.start p.finish := by
  apply p.test (by simp [tall]) _ _ (Context.keepTall (.inl rfl) ..)
  · by_cases e : 0 < leading p.arg
    · refine unused (i := 0) ?_ (fun k => h (.inl ⟨e,k⟩)) (by simp)
      intro j d
      cases j with
      | zero => exact (d rfl).elim
      | succ => rfl
    apply clearShort
    intro j
    cases j with
    | zero => exact Nat.eq_zero_of_not_pos e
    | succ => rfl
  exact fun k => noLambda (fun l => h (.inr ⟨k,l⟩))

theorem Serial.noCreation (p : Serial t ps u) (h : ∀ i ∈ ps, ¬ Creates i) :
    (tall 0).Exact false t u := by
  induction p with
  | nil => exact .refl _ _ _
  | cons p _ i =>
    exact (p.noCreation (h _ (by simp))).trans (i (fun j e => h j (by simp [e])))

theorem Disagree.creates (d : Disagree x y u v) (p : Serial x ps u) (q : Serial y qs v) :
    (∃ i ∈ ps, Creates i) ∧ (∃ j ∈ qs, Creates j) := by
  obtain ⟨l,i,j,r,h⟩ := d
  have e := BinderTest.agree (tallEven 0) l i j r
  exact ⟨Classical.byContradiction fun k => h (e (.inl (p.noCreation
    (fun a g z => k ⟨a,g,z⟩)))),Classical.byContradiction fun k => h (e (.inr (q.noCreation
      (fun b g z => k ⟨b,g,z⟩))))⟩

theorem intervalCreates (p : Serial t ps u) (q : Serial t qs v) (a : Approx v x)
    (b : Approx x u) (e : ¬ H v x) :
    (∃ i ∈ ps, Creates i) ∧ (∃ j ∈ qs, Creates j) :=
  Disagree.creates ⟨.refl _ _,p.red,q.red,approxTrans a b,
    fun d => e (d.2.interval a b).eqH⟩ p q

end RangeH.Marks.Clock
