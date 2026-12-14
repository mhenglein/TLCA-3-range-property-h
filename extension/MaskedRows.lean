import extension.EtaRows
import extension.DemandCriterion

/- A masked occurrence in an operator either is the operator
   itself or propagates through the preceding eta expansions.
   The fresh variable then has an argument, so it cannot be
   the bare result of the test. -/
namespace RangeH.Marks.Clock.EtaRows
open Tm Frontier Guard Hole

variable {i j n : Nat} {a x y f t : Tm}

private theorem upBound (i j : Nat) : i ≤ liftBy i j := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_succ ih

private theorem free (e : ren (liftBy i) a = v j) (l : j < i) : False := by
  cases a with
  | v k => exact Nat.not_le_of_gt l ((Tm.v.inj e) ▸ upBound i k)
  | ap | lam => cases e

private theorem boundVar (p : Mask a i (v j) y) (l : j < i) : False := by
  generalize e : v j = x at p
  cases p with
  | here => exact free e.symm l
  | left | right | abs => cases e

private theorem application (p : Mask a i (ap f t) y) :
    (∃ b c, a = ap b c ∧ ren (liftBy i) b = f ∧ ren (liftBy i) c = t ∧ y = v i) ∨
    (∃ g, Mask a i f g ∧ y = ap g (ren (insert i) t)) ∨
    (∃ u, Mask a i t u ∧ y = ap (ren (insert i) f) u) := by
  generalize e : ap f t = x at p
  cases p with
  | here =>
    cases a with
    | ap => cases e; exact .inl ⟨_,_,rfl,rfl,rfl,rfl⟩
    | v | lam => cases e
  | abs => cases e
  | left h _ => cases e; exact .inr (.inl ⟨_,h,rfl⟩)
  | right _ h => cases e; exact .inr (.inr ⟨_,h,rfl⟩)

private theorem abstraction (p : Mask a i (lam x) y) :
    (∃ b, a = lam b ∧ ren (inc (liftBy i)) b = x ∧ y = v i) ∨
    (∃ z, Mask a (i+1) x z ∧ y = lam z) := by
  generalize e : lam x = t at p
  cases p with
  | here =>
    cases a with
    | lam => cases e; exact .inl ⟨_,rfl,rfl,rfl⟩
    | v | ap => cases e
  | left | right => cases e
  | abs h => cases e; exact .inr ⟨_,h,rfl⟩

private theorem noBase (p : Mask a (i+1) (lam (ap (v 0) (v 1))) y) : False := by
  rcases abstraction p with ⟨b,_,h,_⟩|⟨_,p',rfl⟩
  · cases b with
    | v | lam => cases h
    | ap _ t =>
      have g := (Tm.ap.inj h).2
      cases t with
      | v j =>
        cases j with
        | zero => cases g
        | succ j =>
          have l : liftBy (i+1) j = 0 := Nat.succ.inj (Tm.v.inj g)
          have := upBound (i+1) j
          omega
      | ap | lam => cases g
  rcases application p' with ⟨_,_,_,w,_⟩|⟨_,w,_⟩|⟨_,w,_⟩
  · exact free w (by omega)
  · exact boundVar w (by omega)
  exact boundVar w (by omega)

theorem maskOperator (p : Mask a i (iter n) y) (s : Env) (u : Tm) :
    Red (ap (sub s y) u) (ap (s i) u) := by
  induction n generalizing i y s with
  | zero =>
    rcases abstraction p with ⟨_,_,_,rfl⟩|⟨_,h,_⟩
    · exact .refl _
    exact (noBase h).elim
  | succ n ih =>
    rw [iter,show wk (iter n) = iter n from (iterClosed n).weak _] at p
    rcases abstraction p with ⟨_,_,_,rfl⟩|⟨_,h,rfl⟩
    · exact .refl _
    rcases application h with ⟨_,_,_,_,w,_⟩|⟨g,w,rfl⟩|⟨_,w,_⟩
    · exact (free w (by omega)).elim
    · rw [sub]
      apply (Red.beta _ _).trans
      rw [inst_up]
      exact ih w (push u s)
    exact (boundVar w (by omega)).elim

theorem noReturn (n : Nat) (t) : ¬ Returns (ap (iter n) t) := by
  rintro ⟨_,_,p,h,d⟩
  rcases application p with ⟨_,_,_,_,_,rfl⟩|⟨g,w,rfl⟩|⟨u,_,rfl⟩
  · exact h rfl
  · have r := maskOperator w v (ren (insert 0) t)
    rw [sub_id] at r
    obtain ⟨_,b,f⟩ := d.join r
    obtain ⟨_,_,e,_⟩ := splitNeutral (.var _) f
    rw [Rule.variableFixed b] at e
    cases e
  rw [(iterClosed n).weak] at d
  have r : Red (ap (iter n) u) (lam (ap (v 0) (wk u))) :=
    (iterRed n).apL.trans (.beta _ _)
  obtain ⟨_,b,f⟩ := d.join r
  obtain ⟨_,e,_⟩ := Guard.splitLam f
  rw [Rule.variableFixed b] at e
  cases e

private def Fixed (x : Tm) := ∀ ⦃t⦄, Approx x t → t = x

private theorem varFixed (i) : Fixed (v i) := by
  intro t p
  cases p with
  | erase e => exact (e (.var _ _)).elim
  | var => rfl

private theorem fixedApp (e : Fixed f) (h : Fixed x) (s : Sol (ap f x)) : Fixed (ap f x) := by
  intro t p
  cases p with
  | erase g => exact (g s).elim
  | app p q => rw [e p,h q]

private theorem fixedAbs (e : Fixed x) (s : Sol x) : Fixed (lam x) := by
  intro t p
  cases p with
  | erase g => exact (g (.under s)).elim
  | abs p => rw [e p]

theorem rigidEntry (n i) : Hole.NoReturn (entry n i) := by
  have fixed (m) : Fixed (iter m) := by
    induction m with
    | zero =>
      have h : Sol (ap (v 0) (v 1)) := .app (.var _ _)
      exact fixedAbs (fixedAbs (fixedApp (varFixed _) (varFixed _) h) h) (.under h)
    | succ m ih =>
      rw [iter,show wk (iter m) = iter m from (iterClosed m).weak _]
      have r : Red (ap (iter m) (v 0)) (lam (ap (v 0) (v 1))) :=
        (iterRed m).apL.trans (.beta _ _)
      have s := Sol.back (.under (.app (.var _ _))) r
      exact fixedAbs (fixedApp ih (varFixed _) s) s
  have sol : Sol (entry n i) := ((live _).back (recover (n-i) (call (n+1)))).left
  intro y p
  cases p with
  | erase e => exact (e sol).elim
  | app h _ => rw [fixed _ h]; exact noReturn _ _

theorem rowTest (h : i+i ≤ n) : DemandRun i (row n) id (entry n) :=
  ⟨rowActive h,⟨_,_,rowDemand i n⟩,rigidEntry _ _⟩

theorem noBound : ¬ DemandBound (call 0) := by
  rintro ⟨k,_,h⟩
  exact h _ (enters (k+k)) (rowLive _) _ _ (rowTest (Nat.le_refl _))

theorem repeated (h : i+i ≤ n) : DemandSelection i (row n) (row n) id (entry n) (entry n) := by
  have r := rowActive h
  have d := rowDemand i n
  refine ⟨⟨r.1.1.order,?_,fun _ _ => .refl _ _,fun _ _ => entries ..⟩,r,r.1,
    ⟨_,_,_,d,d,fun _ _ => ⟨.refl _ _,entries ..⟩,fun _ _ => entries ..⟩,rigidEntry _ _⟩
  intro j e
  have v := r.1.1.source j e
  exact ⟨v.1,v.1,v.2,v.2⟩
end RangeH.Marks.Clock.EtaRows
