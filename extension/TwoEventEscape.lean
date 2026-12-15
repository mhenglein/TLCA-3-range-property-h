import extension.TwoEventDepth

/- The selected position must leave every bounded argument depth. -/
namespace RangeH.Marks.Clock.TwoEvent.Track
open Tm Frontier Words Sites

variable {x y : Tm} {p : Addr} {i : Nat} {n m : Nat} {g h : Rule} {s : Nat → Row}

theorem Cut.missing (c : Cut p i y x) : ¬ Live x p := by
  induction c with
  | here => exact fun e => not_sol_bot e.sol
  | under _ t => intro e; cases e with | under l => exact t l
  | left _ _ t => intro e; cases e with | left _ l => exact t l
  | right _ _ t => intro e; cases e with | right _ l => exact t l

theorem Cut.live (c : Cut p i y x) (b : ¬ Sync x y) : Live y p := by
  have sol {a z} (e : Approx a z) (d : ¬ Sync a z) : Sol z :=
    Classical.byContradiction fun k => d ⟨0,.erase (fun v => k (e.sol v)) (fun _ => k)⟩
  induction c with
  | here => exact .here _
  | under c t => exact .under (t (fun k => b (k.abs c.prunes)))
  | left a c t =>
    exact .left (sol (Cut.left a c).prunes b)
      (t (fun k => b (k.app c.prunes (.refl _) (.refl _ _))))
  | right a c t =>
    exact .right (sol (Cut.right a c).prunes b)
      (t (fun k => b ((Sync.refl _).app (.refl _ _) k c.prunes)))

theorem away (k : ∀ i, Ready g h n m (s i) ∧ Follows g h n m (s i) (s (i+1))) :
    ∀ d, ∃ a, ∀ i, a ≤ i → d ≤ (s i).path.count true := by
  have e : Diagram (fun i => (s i).base) (fun i => (s i).top) :=
    diagram (fun i => by
      obtain ⟨l,r,_⟩ := Point.interval (k i).1
      exact approxTrans l r) (fun i => (k i).2.1.1.path.red) (fun i => (k i).2.2.path.red)
  intro d
  obtain ⟨a,b⟩ := e.stabilizes d
  refine ⟨a,?_⟩
  intro i l
  obtain ⟨_,_,u,v,_,w,_,t⟩ := (k i).1.selected
  exact Nat.le_of_not_gt fun h => u.missing ((b i l _ h (w.live t)).mono v)

theorem increase (k : ∀ i, Ready g h n m (s i) ∧ Follows g h n m (s i) (s (i+1))) :
    ∀ b, ∃ i, b ≤ i ∧ (s i).path.count true < (s (i+1)).path.count true := by
  intro b
  apply Classical.byContradiction
  intro z
  have aux (i) (l : b ≤ i) : (s i).path.count true ≤ (s b).path.count true := by
    induction l with
    | refl => exact Nat.le_refl _
    | step h j => exact Nat.le_trans (Nat.le_of_not_gt fun p => z ⟨_,h,p⟩) j
  obtain ⟨a,h⟩ := away k ((s b).path.count true+1)
  have := h (a+b) (by omega)
  have := aux (a+b) (by omega)
  omega

end RangeH.Marks.Clock.TwoEvent.Track
