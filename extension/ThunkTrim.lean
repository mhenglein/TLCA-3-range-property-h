import extension.ThunkSteps
import extension.GrowthAgreement

/- The only allowed erasure returns an application ending in
   exactly the discarded marker. Such an erasure never turns an
   operator into a syntactic lambda. -/
namespace RangeH.Marks.Thunk
open Tm Frontier Clock

inductive Trim (m : Tm) : Tm → Tm → Prop where
  | var (i) : Trim m (v i) (v i)
  | abs {x y} : Trim m x y → Trim m (lam x) (lam y)
  | app {f g x y} : Trim m f g → Trim m x y → Trim m (ap f x) (ap g y)
  | drop {f g} : Trim m (ap f m) (ap g m) → Trim m (wrap m (ap f m)) (ap g m)

def Path (m x y : Tm) := ∃ t, Make m x t ∧ Trim m t y

variable {t u x y z f g m a b : Tm}

theorem Trim.refl (m x) : Trim m x x := by
  induction x with
  | v => exact .var _
  | lam _ i => exact .abs i
  | ap _ _ i j => exact .app i j

theorem Trim.rename (c : Closed m) (p : Trim m x y) (r) :
    Trim m (ren r x) (ren r y) := by
  induction p generalizing r with
  | var => exact .var _
  | abs _ i => exact .abs (i _)
  | app _ _ i j => exact .app (i _) (j _)
  | drop _ i =>
    have e := i r
    simp only [renWrap,ren,c.weak] at e ⊢
    exact .drop e

theorem Trim.map (c : Closed m) (p : Trim m x y) : Trim m (delay x) (delay y) :=
  .abs (p.rename c _)

theorem Trim.par (p : Trim m t u) : Par t u := by
  induction p with
  | var => exact .var _
  | abs _ i => exact .lam i
  | app _ _ i j => exact .ap i j
  | drop _ i =>
    have h := Par.beta (i.mapRen Nat.succ) (Par.refl m)
    rw [← wk,inst_wk] at h
    exact h

theorem Trim.frames (p : Trim m t u) : Rule.frames.Path t u := by
  induction p with
  | var => exact .nil _
  | abs _ i => exact i.abs
  | app _ _ i j => exact i.app j
  | drop _ i => exact (Copies.eraseStep m _).path.trans i

theorem passWrap (a t) : pass (wrap a t) = pass t := by
  change inst (pass (ren Nat.succ t)) (pass a) = pass t
  rw [Register.passRen,← wk,inst_wk]

theorem Trim.pass (p : Trim m t u) : RangeH.pass t = RangeH.pass u := by
  have pair {x y t u : Tm} (f : Tm → Tm → Tm) (p : x = y) (q : t = u) : f x t = f y u := by
    rw [p,q]
  induction p with
  | var => rfl
  | abs _ i => exact congrArg lam i
  | app h _ i j =>
    cases h with
    | var | app | drop => exact pair ap i j
    | abs => exact pair inst (lam.inj i) j
  | drop _ i => exact (passWrap _ _).trans i

theorem Trim.sync (p : Trim m t u) : Sync t u := by
  refine ⟨1,?_⟩
  change Twin (RangeH.pass t) (RangeH.pass u)
  rw [p.pass]
  exact .refl _ _

theorem Path.red (p : Path m t u) : Red t u := by
  obtain ⟨_,g,h⟩ := p
  exact g.returns.red.trans h.par.red

/-- The two forms at which we stop the first phase. The lambda
    case needs no erasure at its root. -/
def Ready (m t u : Tm) :=
  (∃ f g, t = ap f m ∧ u = ap g m) ∨ (∃ b, t = lam (delay b))

theorem Decor.finish (c : Closed m) (p : Decor m t x) :
    ∃ u, Make m t u ∧ Trim m u (encode m x) ∧ Ready m u (encode m x) := by
  induction p with
  | var => exact ⟨_,.refl _,.refl _ _,.inl ⟨_,_,rfl,rfl⟩⟩
  | abs _ i =>
    obtain ⟨_,l,h,_⟩ := i
    exact ⟨_,(l.map c).abs,(h.map c).abs,.inr ⟨_,rfl⟩⟩
  | app _ _ i j =>
    obtain ⟨_,l,h,_⟩ := i
    obtain ⟨_,r,k,_⟩ := j
    exact ⟨_,(l.app (r.map c)).app (.refl _),
      (h.app (k.map c)).app (.refl _ _),.inl ⟨_,_,rfl,rfl⟩⟩
  | hold _ i =>
    obtain ⟨_,l,h,e⟩ := i
    rcases e with ⟨_,_,rfl,z⟩ | ⟨_,rfl⟩
    · rw [z] at h ⊢
      exact ⟨_,l.hold c,.drop h,.inl ⟨_,_,rfl,rfl⟩⟩
    exact ⟨_,(l.hold c).trans (.force _),h,.inr ⟨_,rfl⟩⟩

theorem simulate (c : Closed m) (p : Red x y) : Path m (encode m x) (encode m y) := by
  obtain ⟨_,l,h⟩ := (start _ _).simulate c p
  obtain ⟨_,r,k,_⟩ := h.finish c
  exact ⟨_,l.trans r,k⟩

end RangeH.Marks.Thunk
