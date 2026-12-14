import extension.TwoContractions

/- Keep at least one wrapper at every node. A beta step may leave
   several at the new root or at a substituted occurrence. -/
namespace RangeH.Marks.Wrap
open Tm Frontier

inductive Decor : Tm → Tm → Prop where
  | var (i) : Decor (eta (v i)) (v i)
  | abs {t x} : Decor t x → Decor (eta (lam t)) (lam x)
  | app {t x u y} : Decor t x → Decor u y → Decor (eta (ap t u)) (ap x y)
  | again {t x} : Decor t x → Decor (eta t) x

variable {t u a b x y z f g : Tm} {s r : Env}

theorem start (x) : Decor (encode x) x := by
  induction x with
  | v => exact .var _
  | lam _ i => exact .abs i
  | ap _ _ i j => exact .app i j

theorem Decor.top (p : Decor t x) : ∃ a, t = eta a := by
  cases p <;> exact ⟨_,rfl⟩

theorem Decor.rep (p : Decor t x) : Rep t x := by
  have box {t x} (h : Decor t x) : Boxed t := by
    obtain ⟨_,rfl⟩ := h.top
    exact ⟨_,rfl⟩
  induction p with
  | var => exact .tag (.var _)
  | abs p i => exact .tag (.abs (box p) i)
  | app _ q i j => exact .tag (.app i (box q) j)
  | again _ i => exact .tag i

theorem Decor.rename (p : Decor t x) (r) : Decor (ren r t) (ren r x) := by
  induction p generalizing r with
  | var => rw [etaRen]; exact .var _
  | abs _ i => rw [etaRen]; exact .abs (i _)
  | app _ _ i j => rw [etaRen]; exact .app (i _) (j _)
  | again _ i => rw [etaRen]; exact .again (i _)

theorem Decor.subst (p : Decor t x) (h : ∀ i, Decor (eta (s i)) (r i)) :
    Decor (sub s t) (sub r x) := by
  induction p generalizing s r with
  | var => rw [etaSub]; exact h _
  | abs _ i =>
    rw [etaSub]
    apply Decor.abs
    apply i
    intro k
    cases k with
    | zero => exact .var _
    | succ n =>
      have e := (h n).rename Nat.succ
      rw [etaRen] at e
      exact e
  | app _ _ i j => rw [etaSub]; exact .app (i h) (j h)
  | again _ i => rw [etaSub]; exact .again (i h)

theorem Decor.plug (p : Decor t x) (h : Decor u y) : Decor (inst t u) (inst x y) := by
  apply p.subst
  intro k
  cases k with
  | zero => exact .again h
  | succ => exact .var _

theorem Decor.trim (p : Decor t x) : Trim t (encode x) := by
  induction p with
  | var => exact (Trim.var _).map
  | abs _ i => exact (Trim.abs i).map
  | app _ _ i j => exact (Trim.app i j).map
  | @again t x h i =>
    obtain ⟨_,rfl⟩ := h.top
    cases x <;> exact .drop i

theorem Decor.expose (p : Decor t (lam x)) : ∃ b, Grow t (lam b) ∧ Decor b x := by
  generalize h : lam x = z at p
  induction p with
  | var | app => cases h
  | abs p =>
    cases h
    obtain ⟨_,rfl⟩ := p.top
    exact ⟨_,.openFn _,p⟩
  | again _ i =>
    obtain ⟨_,g,l⟩ := i h
    obtain ⟨_,rfl⟩ := l.top
    exact ⟨_,g.map.trans (.openFn _),l⟩

theorem Decor.apply (h : Decor f (lam b)) (k : Decor u a) :
    ∃ t, Grow (ap f u) t ∧ Decor t (inst b a) := by
  obtain ⟨_,g,p⟩ := h.expose
  obtain ⟨_,rfl⟩ := p.top
  obtain ⟨_,rfl⟩ := k.top
  exact ⟨_,(g.app (.refl _)).trans (.give _ _),p.plug k⟩

theorem Decor.parallel (p : Decor t x) (e : Par x y) : ∃ u, Grow t u ∧ Decor u y := by
  induction p generalizing y with
  | var => cases e; exact ⟨_,.refl _,.var _⟩
  | abs _ i =>
    cases e with | lam e =>
    obtain ⟨_,g,k⟩ := i e
    exact ⟨_,g.abs.map,.abs k⟩
  | app _ _ i j =>
    cases e with
    | ap e d =>
      obtain ⟨_,l,h⟩ := i e
      obtain ⟨_,r,k⟩ := j d
      exact ⟨_,(l.app r).map,.app h k⟩
    | beta e d =>
      obtain ⟨_,l,h⟩ := i (.lam e)
      obtain ⟨_,r,k⟩ := j d
      obtain ⟨_,z,v⟩ := h.apply k
      exact ⟨_,((l.app r).trans z).map,.again v⟩
  | again _ i =>
    obtain ⟨_,g,h⟩ := i e
    exact ⟨_,g.map,.again h⟩

theorem Decor.simulate (p : Decor t x) (e : Red x y) : ∃ u, Grow t u ∧ Decor u y := by
  induction e generalizing t with
  | refl => exact ⟨_,.refl _,p⟩
  | step e _ i =>
    obtain ⟨_,l,h⟩ := p.parallel e
    obtain ⟨_,r,k⟩ := i h
    exact ⟨_,l.trans r,k⟩

theorem simulate (p : Red x y) : Path (encode x) (encode y) := by
  obtain ⟨_,g,h⟩ := (start _).simulate p
  exact ⟨_,g,h.trim⟩

end RangeH.Marks.Wrap
