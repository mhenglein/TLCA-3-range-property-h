import extension.RepackedRows

/- Masking the operator itself leaves an applied variable. A proper
   mask leaves either the result lambda or a smaller operator. The
   bodies of the wrappers use their binders and cannot be whole holes. -/
namespace RangeH.Marks.Clock.RepackedRows
open Tm Frontier Guard Hole

variable {i n : Nat} {a f x y : Tm}

private theorem maskApp (p : Mask a i (ap f x) y) :
    (ren (liftBy i) a = ap f x ∧ y = v i) ∨
    (∃ g, Mask a i f g ∧ y = ap g (ren (insert i) x)) ∨
    (∃ t, y = ap (ren (insert i) f) t) := by
  generalize e : ap f x = z at p
  cases p with
  | here => exact .inl ⟨rfl,rfl⟩
  | abs => cases e
  | left h _ => cases e; exact .inr (.inl ⟨_,h,rfl⟩)
  | right => cases e; exact .inr (.inr ⟨_,rfl⟩)

private theorem maskLam (p : Mask a i (lam x) y) :
    (ren (liftBy i) a = lam x ∧ y = v i) ∨ ∃ z, Mask a (i+1) x z ∧ y = lam z := by
  generalize e : lam x = t at p
  cases p with
  | here => exact .inl ⟨rfl,rfl⟩
  | left | right => cases e
  | abs h => cases e; exact .inr ⟨_,h,rfl⟩

private theorem independent (e : ren (liftBy (i+1)) a = x) :
    inst x (v 0) = inst x (v 1) := by
  rw [← e,inst,inst,sub_ren,sub_ren]
  rfl

private theorem after (h : Red x (v 0)) (p : Red x y) : Red y (v 0) := by
  obtain ⟨_,k,r⟩ := h.join p
  rwa [Rule.variableFixed k] at r

private theorem notHead (h : Red (ap (v 0) x) (v 0)) : False := by
  obtain ⟨_,_,e,_⟩ := splitNeutral (.var _) h
  cases e

private theorem notLam (h : Red (lam x) (v 0)) : False := by
  obtain ⟨_,e,_⟩ := Guard.splitLam h
  cases e

private theorem exposes (n t) : Red (ap (iter n) t) (lam (ap (v 0) (ap (wk t) first))) :=
  (iterRed n).apL.trans (.beta _ _)

private theorem masked (p : Mask a i (iter n) y) (s : Env) (e : s i = v 0) (u : Tm) :
    ¬ Red (ap (sub s y) u) (v 0) := by
  intro h
  induction n generalizing i y s u with
  | zero =>
    rcases maskLam p with ⟨_,rfl⟩|⟨_,m,rfl⟩
    · rw [sub,e] at h
      exact notHead h
    rcases maskLam m with ⟨w,_⟩|⟨_,_,rfl⟩
    · cases independent w
    rw [sub] at h
    have b := after h (Red.beta _ _)
    rw [inst_up,sub] at b
    exact notLam b
  | succ n ih =>
    rw [iter,wrap,show wk (iter n) = iter n from (iterClosed n).weak _] at p
    rcases maskLam p with ⟨_,rfl⟩|⟨_,m,rfl⟩
    · rw [sub,e] at h
      exact notHead h
    rcases maskApp m with ⟨w,_⟩|⟨g,w,rfl⟩|⟨t,rfl⟩
    · cases (Tm.ap.inj (independent w)).2
    · rw [sub] at h
      have b := after h (Red.beta _ _)
      rw [inst_up,sub] at b
      exact ih w (push u s) e _ b
    rw [sub] at h
    have b := after h (Red.beta _ _)
    rw [inst_up,sub,(iterClosed n).weak,(iterClosed n).fixed] at b
    exact notLam (after b (exposes n _))

theorem noReturn (n t) : ¬ Returns (ap (iter n) t) := by
  rintro ⟨_,_,p,h,d⟩
  rcases maskApp p with ⟨_,rfl⟩|⟨g,w,rfl⟩|⟨u,rfl⟩
  · exact h rfl
  · exact masked w v rfl _ (by rwa [sub_id])
  rw [(iterClosed n).weak] at d
  exact notLam (after d (exposes n _))

theorem rigid (n) : ∀ ⦃t⦄, Approx (iter n) t → t = iter n := by
  induction n with
  | zero =>
    have norm : OneRedex.Normal base :=
      .abs (.abs (.app (.var _) (.var _) (.app (.var _) (.var _) (.abs (.abs (.var _))))))
    exact fun _ p => (NormalTest.full norm p).symm
  | succ n ih =>
    rw [iter,wrap,show wk (iter n) = iter n from (iterClosed n).weak _]
    have norm : OneRedex.Normal (pack (v 0)) := .abs (.app (.var _) (.var _) (.var _))
    have live := Sol.back (.under (.app (.var _ _))) (exposes n (pack (v 0)))
    intro t h
    cases h with
    | erase z => exact (z (.under live)).elim
    | abs p =>
      cases p with
      | erase z => exact (z live).elim
      | app p q => rw [ih p,NormalTest.full norm q]

theorem noMask (n x) : Hole.NoReturn (ap (iter n) x) := by
  intro y h
  cases h with
  | erase z => exact (z (Sol.back (.under (.app (.var _ _))) (exposes n x))).elim
  | app p _ => rw [rigid n p]; exact noReturn _ _

end RangeH.Marks.Clock.RepackedRows
