import extension.VeiledArms
import extension.VeiledArgument
import extension.VeiledChart

/- Keep the comparison at the original endpoints. The reductions
   may still carry a different substitution on each side. -/
namespace RangeH.Marks.Clock
open Frontier

variable {x y a b : Tm} {C : Tm → Tm} {c : Aim}

open Tm in
theorem Focus.withArgument {x' y' a' b' : Tm} (t : Sol (ap b b'))
    (i : H x a) (j : H y b) (i' : H x' a')
    (r : Approx b a) (r' : Approx b' a')
    (p : ∀ u, Below u x' → Focus c (fun z => C (ap z u)) x y a b)
    (q : ∀ u, Below u x → Focus c (fun z => C (ap u z)) x' y' a' b') :
    Focus c C (ap x x') (ap y y') (ap a a') (ap b b') := by
  have byx := (Below.eq j).trans ((toBelow r).trans (.eq i.symm))
  have refl : Below x' x' := .eq (.refl _)
  have ub := (toBelow r').trans (.eq i'.symm)
  cases c with
  | equal => exact H.trans (p _ refl) (q _ byx)
  | source => exact Sync.trans (p _ refl) (q _ byx)
  | target => exact Sync.trans (p _ ub) (q _ (.eq i.symm))
  | interval =>
    intro z e d
    cases e with
    | erase w => exact (w t).elim
    | app l k =>
      cases d with
      | erase w => exact (w ((Shape.app l k).sol t)).elim
      | app m n => exact (p _ ub _ l m).trans (q _ ((toBelow m).trans (.eq i.symm)) _ k n)

open L
namespace Events

variable {m n d : Nat} {u v : Tm} {x y a b t : L} {σ τ : MapL}

def OpenChildren (c : Aim) (m n d : Nat) (u v : Tm) (t : L) :=
  ∀ f g a b t' D σ τ, Slot D → Relation.TransGen (Skip m) t' t → Shadow D f t' →
    Inside u f.raw → Inside v g.raw → (u = v → f.raw = g.raw) → Link Eq f g →
    Veil σ → Veil τ → Routes n f g (fill σ a) (fill τ b) →
    Link (Spread d) b a → Focus c D f.raw g.raw a.raw b.raw

theorem ReturnsTo.resolve {x y a b z t : L} {p : Rank} {f : L}
    (h : ReturnsTo n x y (fill σ a) (fill τ b))
    (vs : Veil σ) (vt : Veil τ) (s : Slot C) (l : Link Eq x y) (r : Link (Spread d) b a)
    (i : Inside u x.raw) (j : Inside v y.raw) (eq : u = v → x.raw = y.raw)
    (k : Link Eq z x) (o : Link Eq z t) (sync : Sync (C z.raw) (C x.raw))
    (cut : OpenChildren c m n d u v (ap p f t)) :
    Focus c C x.raw y.raw a.raw b.raw := by
  apply h.undoOpen vs vt s l.raw r
  intro _ _ w paths links
  apply cut _ _ _ _ _ _ _ _ s
    (.single ⟨_,id,w,.right ..,by rw [liftId]⟩)
    ⟨_,Link.raise stableEq k (Eq.refl w),Link.raise stableEq o (Eq.refl w),
      by simpa only [rawRise,id] using sync⟩
    (by rw [rawRise]; exact i) (by rw [rawRise]; exact j)
    (by rw [rawRise,rawRise]; exact eq) (Link.raise stableEq l (Eq.refl w))
    vs vt paths links

end Events

end RangeH.Marks.Clock
