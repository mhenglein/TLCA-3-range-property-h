import extension.ThunkOrder
import extension.Cofinal
import extension.FinalRuns

/- The first phase uses two beta contractions, both with a
   lambda as immediate result. The marker can be any closed term. -/
namespace RangeH.Marks.Thunk
open Tm Frontier Clock

inductive Make (m : Tm) : Tm → Tm → Prop where
  | refl (x) : Make m x x
  | trans {x y z} : Make m x y → Make m y z → Make m x z
  | abs {x y} : Make m x y → Make m (lam x) (lam y)
  | app {f g x y} : Make m f g → Make m x y → Make m (ap f x) (ap g y)
  | call (b a) : Make m (ap (lam (delay b)) (delay a)) (delay (inst b (delay a)))
  | force (b) : Make m (wrap m (lam (delay b))) (lam (delay b))

/-- A decorated term can still carry redundant delays. -/
inductive Decor (m : Tm) : Tm → Tm → Prop where
  | var (i) : Decor m (ap (v i) m) (v i)
  | abs {t x} : Decor m t x → Decor m (lam (delay t)) (lam x)
  | app {t x u y} : Decor m t x → Decor m u y → Decor m (ap (ap t (delay u)) m) (ap x y)
  | hold {t x} : Decor m t x → Decor m (wrap m t) x

variable {x y z f g t u m a b : Tm}

theorem Make.returns (h : Make m x y) : Rule.returns.Path x y := by
  have step (d a) : Rule.returns.Path (ap (lam (lam d)) a) (inst (lam d) a) :=
    .next (.beta (show Rule.returns.use (lam d) a from ⟨_,rfl⟩) (.refl _ _) (.refl _ _)) (.nil _)
  induction h with
  | refl => exact .nil _
  | trans _ _ p q => exact p.trans q
  | abs _ p => exact p.abs
  | app _ _ p q => exact p.app q
  | call b a =>
    have p := step (wk b) (delay a)
    change Rule.returns.Path _ (sub _ (delay b)) at p
    rw [subDelay] at p
    exact p
  | force b =>
    have p := step (ren (inc Nat.succ) (delay b)) m
    change Rule.returns.Path _ (inst (wk (lam (delay b))) m) at p
    rw [inst_wk] at p
    exact p

theorem Make.rename (c : Closed m) (p : Make m x y) (r) : Make m (ren r x) (ren r y) := by
  induction p generalizing r with
  | refl => exact .refl _
  | trans _ _ i j => exact (i _).trans (j _)
  | abs _ i => exact .abs (i _)
  | app _ _ i j => exact .app (i _) (j _)
  | call =>
    simp only [ren,renDelay,ren_inst]
    exact .call _ _
  | force =>
    simp only [renWrap,ren,renDelay,c.weak]
    exact .force _

theorem Make.map (c : Closed m) (p : Make m x y) : Make m (delay x) (delay y) :=
  .abs (p.rename c _)

theorem Make.hold (c : Closed m) (p : Make m x y) : Make m (wrap m x) (wrap m y) :=
  (p.map c).app (.refl _)

theorem start (m x) : Decor m (encode m x) x := by
  induction x with
  | v => exact .var _
  | lam _ p => exact .abs p
  | ap _ _ p q => exact .app p q

theorem Decor.rename (c : Closed m) (p : Decor m t x) (r) : Decor m (ren r t) (ren r x) := by
  induction p generalizing r with
  | var => simp only [ren,c.weak]; exact .var _
  | abs _ i => rw [ren,renDelay]; exact .abs (i _)
  | app _ _ i j => rw [ren,c.weak,ren,renDelay]; exact .app (i _) (j _)
  | hold _ i => rw [renWrap,c.weak]; exact .hold (i _)

theorem Decor.subst {s r : Env} (c : Closed m) (p : Decor m t x)
    (e : ∀ i, Decor m (ap (s i) m) (r i)) : Decor m (sub s t) (sub r x) := by
  induction p generalizing r s with
  | var => simp only [sub,c.fixed]; exact e _
  | abs _ i =>
    rw [sub,subDelay]
    apply Decor.abs
    apply i
    intro j
    cases j with
    | zero => exact .var _
    | succ k =>
      have h := (e k).rename c Nat.succ
      rw [ren,c.weak] at h
      exact h
  | app _ _ i j => rw [sub,c.fixed,sub,subDelay]; exact .app (i e) (j e)
  | hold _ i => rw [subWrap,c.fixed]; exact .hold (i e)

theorem Decor.plug (c : Closed m) (p : Decor m t x) (e : Decor m u y) :
    Decor m (inst t (delay u)) (inst x y) := by
  apply p.subst c
  intro k
  cases k with
  | zero => exact .hold e
  | succ => exact .var _

theorem Decor.expose (c : Closed m) (p : Decor m t (lam x)) :
    ∃ b, Make m t (lam (delay b)) ∧ Decor m b x := by
  generalize h : lam x = z at p
  induction p with
  | var | app => cases h
  | abs p => cases h; exact ⟨_,.refl _,p⟩
  | hold _ i =>
    obtain ⟨_,g,l⟩ := i h
    exact ⟨_,(g.hold c).trans (.force _),l⟩

theorem Decor.parallel (c : Closed m) (p : Decor m t x) (e : Par x y) :
    ∃ u, Make m t u ∧ Decor m u y := by
  induction p generalizing y with
  | var => cases e; exact ⟨_,.refl _,.var _⟩
  | abs _ i =>
    cases e with | lam e =>
    obtain ⟨_,g,k⟩ := i e
    exact ⟨_,(g.map c).abs,.abs k⟩
  | app _ _ i j =>
    cases e with
    | ap e d =>
      obtain ⟨_,l,h⟩ := i e
      obtain ⟨_,r,k⟩ := j d
      exact ⟨_,(l.app (r.map c)).app (.refl _),.app h k⟩
    | beta e d =>
      obtain ⟨_,l,h⟩ := i (.lam e)
      obtain ⟨_,r,k⟩ := j d
      obtain ⟨_,z,v⟩ := h.expose c
      exact ⟨_,(((l.trans z).app (r.map c)).trans (.call _ _)).app (.refl _),
        .hold (v.plug c k)⟩
  | hold _ i =>
    obtain ⟨_,g,h⟩ := i e
    exact ⟨_,g.hold c,.hold h⟩

theorem Decor.simulate (c : Closed m) (p : Decor m t x) (e : Red x y) :
    ∃ u, Make m t u ∧ Decor m u y := by
  induction e generalizing t with
  | refl => exact ⟨_,.refl _,p⟩
  | step e _ i =>
    obtain ⟨_,l,h⟩ := p.parallel c e
    obtain ⟨_,r,k⟩ := i h
    exact ⟨_,l.trans r,k⟩

end RangeH.Marks.Thunk
