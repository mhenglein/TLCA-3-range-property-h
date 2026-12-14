import extension.EtaObservation

/- Every subexpression is assigned a fresh argument. The result
   has a simple syntax closed under ordinary beta reduction.
   A lambda with a lambda body records a genuine abstraction.
   A lambda with an application body can be unwrapped. -/
namespace RangeH.Marks.Wrap
open Tm Frontier

def encode : Tm → Tm
  | v i => eta (v i)
  | lam b => eta (lam (encode b))
  | ap f a => eta (ap (encode f) (encode a))

def Boxed (t : Tm) := ∃ b, t = lam b

/-- The first term represents the second. -/
inductive Rep : Tm → Tm → Prop where
  | var (i) : Rep (v i) (v i)
  | abs {t x} : Boxed t → Rep t x → Rep (lam t) (lam x)
  | app {t x u y} : Rep t x → Boxed u → Rep u y → Rep (ap t u) (ap x y)
  | tag {t x} : Rep t x → Rep (eta t) x

variable {t u a b x y z f g : Tm} {r s : Env} {k : Bool}

theorem boxed (x) : Boxed (encode x) := by cases x <;> exact ⟨_,rfl⟩

theorem representing (x) : Rep (encode x) x := by
  induction x with
  | v => exact .tag (.var _)
  | lam _ i => exact .tag (.abs (boxed _) i)
  | ap _ _ i j => exact .tag (.app i (boxed _) j)

theorem Rep.expansion (e : Rep t x) : Expansion t x := by
  induction e with
  | var => exact .var _
  | abs _ _ i => exact .abs i
  | app _ _ _ i j => exact .app i j
  | tag _ i => exact .add i

theorem Rep.rename (e : Rep t x) (r) : Rep (ren r t) (ren r x) := by
  induction e generalizing r with
  | var => exact .var _
  | abs h _ i => obtain ⟨_,rfl⟩ := h; exact .abs ⟨_,rfl⟩ (i _)
  | app _ h _ i j => obtain ⟨_,rfl⟩ := h; exact .app (i _) ⟨_,rfl⟩ (j _)
  | tag _ i => rw [etaRen]; exact .tag (i _)

theorem Rep.subst (e : Rep t x) (p : ∀ i, Rep (s i) (r i)) :
    Rep (sub s t) (sub r x) := by
  induction e generalizing s r with
  | var => exact p _
  | abs h _ i =>
    obtain ⟨_,rfl⟩ := h
    apply Rep.abs ⟨_,rfl⟩
    apply i
    intro k
    cases k with
    | zero => exact .var _
    | succ => exact (p _).rename _
  | app _ h _ i j => obtain ⟨_,rfl⟩ := h; exact .app (i p) ⟨_,rfl⟩ (j p)
  | tag _ i => rw [etaSub]; exact .tag (i p)

theorem Rep.plug (e : Rep t x) (h : Rep u y) : Rep (inst t u) (inst x y) := by
  apply e.subst
  intro i
  cases i with
  | zero => exact h
  | succ => exact .var _

theorem encodeRen (x r) : encode (ren r x) = ren r (encode x) := by
  induction x generalizing r <;> simp_all only [encode,ren,etaRen]

theorem shape (p : Shape k x y) : Shape k (encode x) (encode y) := by
  have tag {t u} (e : Shape k t u) : Shape k (eta t) (eta u) :=
    .abs (.app (e.mapRen _) (.var _))
  induction p with
  | var => exact .refl _ _
  | abs _ i => exact tag (.abs i)
  | app _ _ i j => exact tag (.app i j)
  | erase h w =>
    exact .erase (fun e => h ((representing _).expansion.live.mp e))
      (fun a e => w a ((representing _).expansion.live.mp e))

theorem Rep.dead (e : Rep t x) (h : Rep u y) (l : ¬ Sol t)
    (w : k = true → ¬ Sol u) : Shape k x y :=
  .erase (fun s => l (e.expansion.live.mpr s)) (fun i s => w i (h.expansion.live.mpr s))

theorem tagInv (e : Shape k (eta t) (eta u)) : Shape k t u := by
  have wrap {x} (s : Sol x) : Sol (ap (wk x) (v 0)) := by
    cases etaSol s with | under h => exact h
  cases e with
  | erase l w => exact .erase (fun s => l (etaSol s)) (fun i s => w i (etaSol s))
  | abs e =>
    cases e with
    | erase l w => exact .erase (fun s => l (wrap s)) (fun i s => w i (wrap s))
    | app e _ =>
      have h := e.plug (Shape.refl k (v 0))
      rwa [inst_wk,inst_wk] at h

theorem Rep.reflect (e : Rep t x) (h : Rep u y) (l : Shape k t u) : Shape k x y := by
  induction e generalizing u y with
  | var =>
    cases l with
    | erase d => exact (d (.var _ _)).elim
    | var => cases h; exact .var _
  | app a b c i j =>
    cases l with
    | erase d g => exact (Rep.app a b c).dead h d g
    | app l r =>
      cases h with | app h _ p =>
      exact .app (i h l) (j p r)
  | abs w a i =>
    cases l with
    | erase d g => exact (Rep.abs w a).dead h d g
    | abs l =>
      cases h with
      | abs _ h => exact .abs (i h l)
      | tag h =>
        obtain ⟨_,rfl⟩ := w
        cases l with | erase d g =>
        exact (Rep.abs ⟨_,rfl⟩ a).dead (.tag h)
          (fun s => by cases s; exact d (by assumption))
          (fun p s => by cases s; exact g p (by assumption))
  | tag a i =>
    cases l with
    | erase d g => exact (Rep.tag a).dead h d g
    | abs l =>
      cases h with
      | tag h => exact i h (tagInv (.abs l))
      | abs w h =>
        obtain ⟨_,rfl⟩ := w
        cases l with | erase d g =>
        exact (Rep.tag a).dead (.abs ⟨_,rfl⟩ h)
          (fun s => by cases s; exact d (by assumption))
          (fun p s => by cases s; exact g p (by assumption))

theorem shapeIff : Shape k (encode x) (encode y) ↔ Shape k x y :=
  ⟨(representing _).reflect (representing _),shape⟩

end RangeH.Marks.Wrap
