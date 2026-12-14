import extension.BypassAgreement
import extension.DecodeBeta

/- Put a dummy binder in every body and around every argument.
   The marker supplied to that binder need carry no information.
   Representatives allow arbitrary markers, even at open terms. -/
namespace RangeH.Marks.Thunk
open Tm Frontier

def delay (t : Tm) := lam (wk t)

def wrap (a t : Tm) := ap (delay t) a

def encode (a : Tm) : Tm → Tm
  | v i => ap (v i) a
  | lam b => lam (delay (encode a b))
  | ap f x => ap (ap (encode a f) (delay (encode a x))) a

inductive Rep : Tm → Tm → Prop where
  | var (i a) : Rep (ap (v i) a) (v i)
  | abs {t x} : Rep t x → Rep (lam (delay t)) (lam x)
  | app {t x u y} (a) : Rep t x → Rep u y → Rep (ap (ap t (delay u)) a) (ap x y)
  | hold {t x} (a) : Rep t x → Rep (wrap a t) x

variable {t u a b x y d : Tm} {s r : Env}

theorem renDelay (r t) : ren r (delay t) = delay (ren r t) := by
  rw [delay,ren,ren_wk]; rfl

theorem subDelay (s t) : sub s (delay t) = delay (sub s t) := by
  rw [delay,sub,sub_wk]; rfl

theorem subWrap (s a t) : sub s (wrap a t) = wrap (sub s a) (sub s t) := by
  rw [wrap,sub,subDelay]; rfl

theorem renWrap (r a t) : ren r (wrap a t) = wrap (ren r a) (ren r t) := by
  rw [wrap,ren,renDelay]; rfl

theorem release (a t) : Red (wrap a t) t := by
  have e := Red.beta (wk t) a
  rw [inst_wk] at e
  exact e

theorem represent (a x) : Rep (encode a x) x := by
  induction x with
  | v => exact .var _ _
  | lam _ i => exact .abs i
  | ap _ _ i j => exact .app _ i j

theorem Rep.rename (p : Rep t x) (r) : Rep (ren r t) (ren r x) := by
  induction p generalizing r with
  | var => exact .var _ _
  | abs _ i => rw [ren,renDelay]; exact .abs (i _)
  | app _ _ _ i j => rw [ren,ren,renDelay]; exact .app _ (i _) (j _)
  | hold _ _ i => rw [renWrap]; exact .hold _ (i _)

theorem Rep.remark {f : Tm} (h : Rep (ap f a) x) (b) : Rep (ap f b) x := by
  cases h with
  | var => exact .var _ _
  | app _ p q => exact .app _ p q
  | hold _ p => exact .hold _ p

theorem Rep.subst (p : Rep t x) (h : ∀ i a, Rep (ap (s i) a) (r i)) :
    Rep (sub s t) (sub r x) := by
  induction p generalizing s r with
  | var => exact h _ _
  | app _ _ _ i j => rw [sub,sub,subDelay]; exact .app _ (i h) (j h)
  | hold _ _ i => rw [subWrap]; exact .hold _ (i h)
  | abs _ i =>
    rw [sub,subDelay]
    apply Rep.abs
    apply i
    intro k a
    cases k with
    | zero => exact .var _ _
    | succ n => exact ((h n a).rename Nat.succ).remark a

theorem Rep.plug (p : Rep t x) (h : Rep u y) :
    Rep (inst t (delay u)) (inst x y) := by
  apply p.subst
  intro k a
  cases k with
  | zero => exact .hold _ h
  | succ => exact .var _ _

theorem delayPar (p : Par (delay t) u) : ∃ d, u = delay d ∧ Par t d := by
  cases p with | lam p =>
  obtain ⟨_,k,rfl⟩ := Wrap.renameInv p
  exact ⟨_,rfl,k⟩

theorem absInv (h : Rep (lam (delay t)) (lam x)) : Rep t x := by
  generalize e : lam (delay t) = z at h
  cases h with
  | hold => cases e
  | @abs u _ p =>
  have v : wk t = wk u := lam.inj (lam.inj e)
  have eq := congrArg (fun q => inst q ident) v
  simp only [inst_wk] at eq
  rwa [eq]

theorem Rep.par (e : Rep t x) (p : Par t u) : ∃ y, Par x y ∧ Rep u y := by
  induction e generalizing u with
  | var =>
    cases p with | ap q =>
    cases q
    exact ⟨_,.var _,.var _ _⟩
  | abs _ i =>
    cases p with | lam p =>
    obtain ⟨_,rfl,d⟩ := delayPar p
    obtain ⟨_,k,w⟩ := i d
    exact ⟨_,.lam k,.abs w⟩
  | hold _ _ i =>
    cases p with
    | ap p =>
      obtain ⟨_,rfl,d⟩ := delayPar p
      obtain ⟨_,k,w⟩ := i d
      exact ⟨_,k,.hold _ w⟩
    | beta p =>
      obtain ⟨_,d,rfl⟩ := Wrap.renameInv p
      rw [inst_wk]
      exact i d
  | app _ h _ i j =>
    cases p with | ap p =>
    cases p with
    | ap p q =>
      obtain ⟨_,rfl,d⟩ := delayPar q
      obtain ⟨_,k,w⟩ := i p
      obtain ⟨_,l,r⟩ := j d
      exact ⟨_,.ap k l,.app _ w r⟩
    | beta p q =>
      cases h with | abs h =>
      obtain ⟨_,rfl,d⟩ := delayPar p
      obtain ⟨_,rfl,v⟩ := delayPar q
      obtain ⟨_,k,w⟩ := i (.lam p)
      obtain ⟨_,l,r⟩ := j v
      cases k with | lam k =>
      have w := absInv w
      rw [inst,subDelay]
      exact ⟨_,.beta k l,.hold _ (w.plug r)⟩

theorem Rep.red (e : Rep t x) (p : Red t u) : ∃ y, Red x y ∧ Rep u y := by
  induction p generalizing x with
  | refl => exact ⟨_,.refl _,e⟩
  | step p _ i =>
    obtain ⟨_,q,k⟩ := e.par p
    obtain ⟨_,r,w⟩ := i k
    exact ⟨_,.step q r,w⟩

end RangeH.Marks.Thunk
