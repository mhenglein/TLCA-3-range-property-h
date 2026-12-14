import extension.ForwardArgument

/- An interval in the preorder can contain several different
   H-classes. Compare the operators before working on arguments. -/
namespace RangeH.Marks.Clock
open Frontier Tm

def operatorOf : Tm → Tm
  | ap f _ => f
  | x => x

def OneClass (f g : Tm) := ∀ t, Below f t → Below t g → H f t

def FixedOperators (c : Aim) (x y a b : Tm) : Prop :=
  match c with
  | .equal => H x y
  | .source => Sync x y
  | .target => Below b x ∧ Sync b a
  | .interval => Below b x ∧ ∀ t, Approx b t → Approx t a → H b t

def StableEdge (c : Aim) (early late x y : Tm) :=
  match c with
  | .equal => H x y
  | .source => Sync x y
  | .target => OneClass early late ∧
      ∀ a b, Below early b → Approx b a → Below a late → Sync b a
  | .interval => OneClass early late

variable {x y a b u v f g i j first last : Tm} {c : Aim}

theorem toBelow (e : Approx x y) : Below x y :=
  Directed.below ⟨_,_,.refl _,.refl _,e⟩

theorem StableEdge.fixOp (e : StableEdge c first last f g)
    (l : Below first j) (r : Below i last) (d : Below first f)
    (k : Approx j i) : FixedOperators c f g i j := by
  have le := toBelow k
  cases c with
  | equal | source => exact e
  | target =>
    exact ⟨Below.trans (.eq (e.1 j l (le.trans r)).symm) d,e.2 i j l k r⟩
  | interval =>
    have h := e j l (le.trans r)
    exact ⟨Below.trans (.eq h.symm) d,fun t p q =>
      h.symm.trans (e t (l.trans (toBelow p)) ((toBelow q).trans r))⟩

theorem Focus.rightOnly {C : Tm → Tm} (s : Slot C) (t : Sol (ap j b))
    (e : Approx f g) (d : Approx j i) (h : FixedOperators c f g i j)
    (q : ∀ u, Below u f → Focus c (fun z => C (ap u z)) x y a b) :
    Focus c C (ap f x) (ap g y) (ap i a) (ap j b) := by
  cases c with
  | equal =>
    exact H.trans (q f (.refl _)) (s.eqH (.app h (.refl _)))
  | source =>
    exact Sync.trans (q f (.refl _)) (s.sync (.app e (.refl _ _))
      (Sync.app h e (.refl _) (.refl _ _)))
  | target =>
    exact Sync.trans (q j h.1) (s.sync (.app d (.refl _ _))
      (Sync.app h.2 d (.refl _) (.refl _ _)))
  | interval =>
    intro z k m
    cases k with
    | erase z => exact (z t).elim
    | app l k =>
      cases m with
      | erase w => exact (w ((Shape.app l k).sol t)).elim
      | app d m =>
        exact (q j h.1 _ k m).trans (s.eqH (.app (h.2 _ l d) (.refl _)))

theorem Parts.operators (p : Parts x y) : Below (operatorOf x) (operatorOf y) := by
  obtain ⟨_,_,_,_,rfl,rfl,e,_⟩ := p
  exact e

theorem Split.operators {n t u} (h : Split n t u) (p : ∃ z, Turn t.raw z) :
    Red (operatorOf t.raw) (operatorOf u.raw) := by
  obtain ⟨_,p⟩ := p
  obtain ⟨_,_,e⟩ := p.source
  cases t with
  | v | lam => cases e
  | ap =>
    obtain ⟨_,_,rfl,f,_⟩ := h.2 rfl
    exact f.raw

end RangeH.Marks.Clock
