import extension.PaddedRows
import extension.MaskedRows
import extension.NormalTest

/- A hole in the operator can reach the head with an argument.
   A hole in the padding leaves the operator untouched, so the
   result still exposes a lambda. Neither returns a bare variable. -/
namespace RangeH.Marks.Clock.PaddedRows
open Tm Frontier Guard Hole

variable {i n : Nat} {a f x y u : Tm}

private theorem maskApp (p : Mask a i (ap f x) y) :
    (∃ t, ren (liftBy i) t = x ∧ y = v i) ∨
    (∃ g, Mask a i f g ∧ y = ap g (ren (insert i) x)) ∨
    (∃ t, y = ap (ren (insert i) f) t) := by
  generalize e : ap f x = z at p
  cases p with
  | here =>
    cases a with
    | ap => cases e; exact .inl ⟨_,rfl,rfl⟩
    | v | lam => cases e
  | abs => cases e
  | left h _ => cases e; exact .inr (.inl ⟨_,h,rfl⟩)
  | right => cases e; exact .inr (.inr ⟨_,rfl⟩)

private theorem maskLam (p : Mask a i (lam x) y) :
    y = v i ∨ ∃ z, Mask a (i+1) x z ∧ y = lam z := by
  generalize e : lam x = t at p
  cases p with
  | here => exact .inl rfl
  | left | right => cases e
  | abs h => cases e; exact .inr ⟨_,h,rfl⟩

private theorem after (h : Red x (v 0)) (p : Red x y) : Red y (v 0) := by
  obtain ⟨_,k,r⟩ := h.join p
  rwa [Rule.variableFixed k] at r

private theorem notHead (h : Red (ap (v 0) x) (v 0)) : False := by
  obtain ⟨_,_,e,_⟩ := splitNeutral (.var _) h
  cases e

theorem exposes (n t) : Red (ap (iter n) t) (lam (ap (v 0) (wk t))) :=
  (iterRed n).apL.trans (.beta _ _)

private theorem notBare (h : Red (ap (iter n) x) (v 0)) : False := by
  obtain ⟨_,e,_⟩ := Guard.splitLam (after h (exposes n x))
  cases e

private theorem masked (p : Mask a i (iter n) y) (s : Env) (e : s i = v 0) (u : Tm) :
    ¬ Red (ap (sub s y) u) (v 0) := by
  intro h
  induction n generalizing i y s u with
  | zero =>
    have z := after h (EtaRows.maskOperator (n := 0) p s u)
    rw [e] at z
    exact notHead z
  | succ n ih =>
    rw [iter,wrap,show wk (iter n) = iter n from (iterClosed n).weak _] at p
    rcases maskLam p with rfl|⟨_,m,rfl⟩
    · rw [sub,e] at h
      exact notHead h
    rcases maskApp m with ⟨t,w,_⟩|⟨g,w,rfl⟩|⟨t,rfl⟩
    · cases t with
      | v | lam => cases w
      | ap _ r =>
        have z := (Tm.ap.inj w).2
        cases r <;> cases z
    · rw [sub] at h
      have b := after h (Red.beta _ _)
      rw [inst_up,sub] at b
      exact ih w (push u s) e _ b
    rw [sub] at h
    have b := after h (Red.beta _ _)
    rw [inst_up,sub,(iterClosed n).weak,(iterClosed n).fixed] at b
    exact notBare b

theorem noReturn (n t) : ¬ Returns (ap (iter n) t) := by
  rintro ⟨_,_,p,h,d⟩
  rcases maskApp p with ⟨_,_,rfl⟩|⟨g,w,rfl⟩|⟨u,rfl⟩
  · exact h rfl
  · exact masked w v rfl _ (by rwa [sub_id])
  rw [(iterClosed n).weak] at d
  exact notBare d

private def Fixed (x : Tm) := ∀ ⦃t⦄, Approx x t → t = x

private theorem ofNormal (p : OneRedex.Normal x) : Fixed x :=
  fun _ h => (NormalTest.full p h).symm

private theorem fixedApp (e : Fixed f) (h : Fixed x) (s : Sol (ap f x)) : Fixed (ap f x) := by
  intro t p
  cases p with
  | erase g => exact (g s).elim
  | app p q => rw [e p,h q]

theorem rigid (n) : ∀ ⦃t⦄, Approx (iter n) t → t = iter n := by
  induction n with
  | zero => exact ofNormal (.abs (.abs (.app (.var _) (.var _) (.var _))))
  | succ n ih =>
    rw [iter,wrap,show wk (iter n) = iter n from (iterClosed n).weak _]
    have hold : Fixed (ap ident (v 0)) :=
      fixedApp (ofNormal (.abs (.var _))) (ofNormal (.var _))
        (Sol.back (.var _ _) (.beta _ _))
    have live := Sol.back (.under (.app (.var _ _))) (exposes n (ap ident (v 0)))
    intro t h
    cases h with
    | erase z => exact (z (.under live)).elim
    | abs p => rw [fixedApp ih hold live p]

theorem noMask (n x) : Hole.NoReturn (ap (iter n) x) := by
  intro y h
  cases h with
  | erase z => exact (z (Sol.back (.under (.app (.var _ _))) (exposes n x))).elim
  | app p _ => rw [rigid n p]; exact noReturn _ _

end RangeH.Marks.Clock.PaddedRows
