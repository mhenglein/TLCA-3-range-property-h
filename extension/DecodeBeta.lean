import extension.WrappedTerms

/- A parallel step may open several wrappers and fire the original
   abstraction at the same time. Decode this as one parallel step. -/
namespace RangeH.Marks.Wrap
open Tm Frontier

variable {t u a b x y z f g : Tm}

private theorem renameInv {r} (p : Par (ren r t) u) :
    ∃ v, Par t v ∧ u = ren r v := by
  induction t generalizing r u with
  | v => cases p; exact ⟨_,.var _,rfl⟩
  | lam _ i =>
    cases p with | lam p =>
    obtain ⟨_,q,rfl⟩ := i p
    exact ⟨_,.lam q,rfl⟩
  | ap f a i j =>
    generalize e : ren r f = w
    change Par (ap (ren r f) _) _ at p
    rw [e] at p
    cases p with
    | ap p q =>
      rw [← e] at p
      obtain ⟨_,l,rfl⟩ := i p
      obtain ⟨_,k,rfl⟩ := j q
      exact ⟨_,.ap l k,rfl⟩
    | beta p q =>
      cases f with
      | v | ap => cases e
      | lam =>
        cases e
        obtain ⟨w,l,d⟩ := i (r := r) (.lam p)
        obtain ⟨_,k,rfl⟩ := j q
        cases l with | lam l =>
        cases d
        exact ⟨_,.beta l k,(ren_inst _ _ _).symm⟩

private theorem tagBody (p : Par (ap (wk t) (v 0)) a) :
    ∃ u, Par t u ∧ (a = ap (wk u) (v 0) ∨ (Boxed t ∧ u = lam a)) := by
  generalize e : wk t = w at p
  cases p with
  | ap p q =>
    cases q
    rw [← e] at p
    obtain ⟨_,d,rfl⟩ := renameInv p
    exact ⟨_,d,.inl rfl⟩
  | beta p q =>
    cases q
    cases t with
    | v | ap => cases e
    | lam =>
      cases e
      obtain ⟨_,d,rfl⟩ := renameInv p
      rw [freshArg]
      exact ⟨_,.lam d,.inr ⟨⟨_,rfl⟩,rfl⟩⟩

theorem Boxed.par (w : Boxed t) (e : Par t u) : Boxed u := by
  obtain ⟨_,rfl⟩ := w
  cases e
  exact ⟨_,rfl⟩

private def Active (t u x : Tm) :=
  Boxed t → ∀ ⦃b⦄, u = lam b → ∀ ⦃a y z⦄, Boxed a → Rep a z → Par y z →
    ∃ w, Par (ap x y) w ∧ Rep (inst b a) w

private theorem decode (h : Rep t x) (e : Par t u) :
    ∃ y, Par x y ∧ Rep u y ∧ Active t u x := by
  induction h generalizing u with
  | var =>
    cases e
    exact ⟨_,.var _,.var _,by rintro ⟨_,d⟩; cases d⟩
  | abs p _ i =>
    cases e with | lam e =>
    obtain ⟨_,l,k,_⟩ := i e
    refine ⟨_,.lam l,.abs (p.par e) k,?_⟩
    rintro _ _ d _ _ _ _ h q
    cases d
    exact ⟨_,.beta l q,k.plug h⟩
  | app _ p _ i j =>
    have stop {x y z} : Active (ap x y) u z := by rintro ⟨_,d⟩; cases d
    cases e with
    | ap a b =>
      obtain ⟨_,l,d,_⟩ := i a
      obtain ⟨_,r,k,_⟩ := j b
      exact ⟨_,.ap l r,.app d (p.par b) k,stop⟩
    | beta a b =>
      obtain ⟨_,_,_,f⟩ := i (.lam a)
      obtain ⟨_,r,k,_⟩ := j b
      obtain ⟨_,l,d⟩ := f ⟨_,rfl⟩ rfl (p.par b) k r
      exact ⟨_,l,d,stop⟩
  | tag _ i =>
    cases e with | lam e =>
    obtain ⟨_,p,h⟩ := tagBody e
    obtain ⟨_,l,k,m⟩ := i p
    rcases h with rfl|⟨d,rfl⟩
    · refine ⟨_,l,.tag k,?_⟩
      rintro _ _ eq _ _ _ w b q
      cases eq
      rw [etaApp]
      exact ⟨_,.ap l q,.app k w b⟩
    exact ⟨_,l,k,fun _ => m d⟩

theorem Rep.par (h : Rep t x) (e : Par t u) : ∃ y, Par x y ∧ Rep u y := by
  obtain ⟨_,l,k,_⟩ := decode h e
  exact ⟨_,l,k⟩

theorem Rep.red (h : Rep t x) (e : Red t u) : ∃ y, Red x y ∧ Rep u y := by
  induction e generalizing x with
  | refl => exact ⟨_,.refl _,h⟩
  | step p _ i =>
    obtain ⟨_,k,w⟩ := h.par p
    obtain ⟨_,q,z⟩ := i w
    exact ⟨_,.step k q,z⟩

end RangeH.Marks.Wrap
