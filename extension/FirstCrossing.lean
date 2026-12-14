import extension.RootCrossing

/- Stop at the first obstruction. While both reductions cross the
   root we can advance the two sources together. If both divide,
   pass to smaller targets. This leaves just one crossing. -/
namespace RangeH.Marks.Clock
open Tm Frontier
namespace Rule

variable {g h : Rule} {t u f a k b x y z v d w : Tm} {m n : Nat} {c : Aim}

/-- At the final comparison one path crosses while the other
    divides. The direction of componentwise order is determined. -/
def Mismatch (g h : Rule) (x y u v : Tm) :=
  (g.Crosses x u ∧ h.Divides y v ∧ Parts x u) ∨
  (g.Divides x u ∧ h.Crosses y v ∧ Parts v y)

def Obstacle (g h : Rule) (c : Aim) (x y u v : Tm) :=
  ∃ x' y' u' v', Inside x x' ∧ Inside y y' ∧ Inside u u' ∧ Inside v v' ∧
    Approx x' y' ∧ g.Path x' u' ∧ h.Path y' v' ∧ Approx v' u' ∧
      (¬ c.agrees x' y' u' v') ∧ Sol x' ∧ Mismatch g h x' y' u' v'

theorem variableFixed {i} (e : Red (.v i) t) : t = .v i := by
  generalize eq : Tm.v i = w at e
  induction e with
  | refl => rfl
  | step d _ ih => cases eq; cases d; exact ih rfl

private theorem partsOf {f a} (e : Approx (ap f a) x) (s : Sol (ap f a)) :
    Parts (ap f a) x :=
  Divides.order (g := any) ⟨_,_,_,_,rfl,rfl,.nil _,.nil _⟩ e s

private theorem firstAt (p : g.Path x u) (q : h.Path y v) (l : Approx x y)
    (r : Approx v u) (ix : Inside f x) (iy : Inside a y) (iu : Inside k u) (iv : Inside b v)
    (ne : ¬ c.agrees x y u v) : Obstacle g h c f a k b := by
  generalize sz : weight u = n
  induction n using Nat.strongRecOn generalizing x y u v with
  | ind n outer =>
    have s := Aim.live p.red q.red r ne
    obtain ⟨m,t,run⟩ := completeExists s
    induction m using Nat.strongRecOn generalizing x y t with
    | ind m inner =>
      have live := (l.sol s).fwd q.red
      cases l with
      | erase e => exact (e s).elim
      | var i =>
        cases variableFixed p.red
        cases variableFixed q.red
        apply (ne ?_).elim
        cases c with
        | equal => exact H.refl _
        | source | target => exact Sync.refl _
        | interval =>
          intro _ e _
          cases e with
          | erase d => exact (d (.var _ _)).elim
          | var => exact .refl _
      | abs l =>
        obtain ⟨_,rfl,i⟩ := p.under
        obtain ⟨_,rfl,j⟩ := q.under
        cases r with
        | erase d => exact (d live).elim
        | abs r =>
          rw [weight] at sz
          exact outer _ (by omega) i j l r ix.under iy.under iu.under iv.under
            (fun d => ne (Aim.abs live d l r)) rfl
      | @app x₁ y₁ x₂ y₂ e d =>
        have src := Shape.app e d
        rcases p.casesApp with split|cross
        · rcases q.casesApp with split'|cross'
          · obtain ⟨_,_,u₁,u₂,eq,rfl,i,j⟩ := split
            obtain ⟨_,_,v₁,v₂,eq',rfl,w,z⟩ := split'
            cases eq
            cases eq'
            cases r with
            | erase t => exact (t live).elim
            | app h k' =>
              rw [weight] at sz
              by_cases good : c.agrees x₁ y₁ u₁ v₁
              · exact outer _ (by omega) j z d k' ix.right iy.right iu.right iv.right
                  (fun t => ne (Aim.app live good e h t d k')) rfl
              exact outer _ (by omega) i w e h ix.left iy.left iu.left iv.left good rfl
          have ord := split.order src s
          have parts : Parts v u := by
            obtain ⟨_,_,_,_,_,rfl,_⟩ := split
            cases r with
            | erase t => exact (t live).elim
            | app i j => exact partsOf (.app i j) live
          exact ⟨_,_,_,_,ix,iy,iu,iv,src,p,q,r,ne,s,.inr ⟨split,cross',parts.trans ord⟩⟩
        rcases q.casesApp with split'|cross'
        · have ord := split'.back src s
          have parts : Parts v u := by
            obtain ⟨_,_,_,_,_,rfl,_⟩ := split'
            exact partsOf r live
          exact ⟨_,_,_,_,ix,iy,iu,iv,src,p,q,r,ne,s,.inl ⟨cross,split',ord.trans parts⟩⟩
        have pos := cross.moves s run
        obtain ⟨moves,stop⟩ := run
        cases moves with
        | nil => cases pos
        | next j w =>
          obtain ⟨_,j',l',_⟩ := j.matching src s
          exact inner _ (Nat.lt_succ_self _) (cross.cut j) (cross'.cut j') l'
            (ix.next j) (iy.next j')
            (fun t => ne (Aim.undo src s (.next j (.nil _)) (.next j' (.nil _)) r live
              (.nil _) (.nil _) t)) (s.fwd j.red) _ ⟨w,stop⟩

theorem firstCrossing (l : Approx x y) (p : g.Path x u) (q : h.Path y v)
    (r : Approx v u) (ne : ¬ c.agrees x y u v) : Obstacle g h c x y u v :=
  firstAt p q l r (.refl _) (.refl _) (.refl _) (.refl _) ne

/-- Only the forward comparisons are needed for the lower path,
    only the backward comparisons for the upper. -/
theorem noCrossing (l : Approx x y) (p : g.Path x u) (q : h.Path y v)
    (r : Approx v u)
    (left : ∀ ⦃a b⦄, Inside x a → Inside u b → Sol a → g.Crosses a b → ¬ Parts a b)
    (right : ∀ ⦃a b⦄, Inside y a → Inside v b → Sol a → h.Crosses a b → ¬ Parts b a) :
    Sync x y ∧ Sync v u := by
  have check (c : Aim) : c.agrees x y u v := by
    apply Classical.byContradiction
    intro e
    obtain ⟨_,_,_,_,a,b,i,j,l',_,_,_,_,s,z⟩ := firstCrossing l p q r e
    rcases z with ⟨k,_,d⟩|⟨_,k,d⟩
    · exact left a i s k d
    exact right b j (l'.sol s) k d
  exact ⟨check .source,check .target⟩

end Rule

end RangeH.Marks.Clock
