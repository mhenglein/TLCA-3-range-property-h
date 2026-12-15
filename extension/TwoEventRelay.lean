import extension.TwoEventLeaf

/- The middle remains in the original class while one selected
   variable leaf repeatedly lands at an address in the other class. -/
namespace RangeH.Marks.Clock.TwoEvent.Track
open Tm Frontier Words Words.Tree

variable {x y z a b l r s : Tm} {g h : Rule} {n m : Nat} {t : Tree} {k p : Addr} {i : Nat}

theorem Layers.copy (e : Layers g n y l) (c : g.Down) (d : Approx x y) :
    ∃ w, Layers g n x w ∧ Approx w l ∧ (Sync w l ↔ Sync x y) := by
  induction e generalizing x with
  | nil => exact ⟨_,.nil _,d,Iff.rfl⟩
  | next a _ i =>
    obtain ⟨_,e,f⟩ := a.copy c d
    obtain ⟨_,k,l,r⟩ := i f.shape.2
    exact ⟨_,.next e k,l,r.trans f.sync.symm⟩

structure Frame (g h : Rule) (n m : Nat) (x z y l r : Tm) : Prop where
  middle : Approx x z
  top : Approx z y
  strict : ¬ H x z
  upper : Layers g n y l
  lower : Layers h m x r
  matchAt : Approx l r

/-- The old erasure lies above the whole bottom, so its distinguished
    descendants can be picked without losing the strict comparison. -/
structure Mark (x z : Tm) (t : Tree) (k : Addr) : Prop where
  source : raw t = z
  bound : Approx x (erase k t)
  need : ¬ Sync (erase k t) z

theorem via {e : Tm} (f : Frame g h n m x z y l r) (c : g.Down) (a : Mark x z t k)
    (pe : Layers g n z e) (el : Approx e l) :
    ∃ d u v p i w b o, Layers g n x d ∧ Layers g n z e ∧
      Frame g h n m d e r v v ∧ Approx e l ∧ Travel g n t u ∧ raw u = e ∧
      At u p w ∧ k ∈ w ∧ Cut p i e b ∧ Approx d b ∧ (¬ Sync b e) ∧
      Cut p i r o ∧ Approx b o ∧ (¬ Sync o r) := by
  obtain ⟨u,j,tr,eq,pj,hj⟩ := pe.down (k := k) c a.source (.refl _ _)
  obtain ⟨d,pd,dj,_⟩ := pj.copy c a.bound
  have du := approxTrans dj (forgetTwin hj)
  have need : ¬ Sync (erase k u) (raw u) := by
    obtain ⟨ss,y,b⟩ := tr.trace.plan
    intro e
    have w : Sync (runPlan ss (erase k t)) (runPlan ss (raw t)) := by
      rw [y]
      exact Sync.trans ⟨0,b k⟩ e
    exact a.need (a.source ▸ (planSync ss (pruning k t)).mp w)
  obtain ⟨p,i,w,b,atb,letter,cut,eb,nb⟩ := select .hole need
  change ¬ Sync b (raw u) at nb
  rw [eq] at cut nb
  have de := approxTrans du (pruning _ _)
  rw [eq] at de
  have er := approxTrans el f.matchAt
  obtain ⟨o,co,bo,no⟩ := cut.transfer er nb
  obtain ⟨v,qv,pv⟩ := pd.cross f.lower
  have ne : ¬ H d e := fun k => f.strict (pd.path.red.eqH.trans (k.trans pe.path.red.eqH.symm))
  exact ⟨d,u,v,p,i,w,b,o,pd,pe,⟨de,er,ne,pv,qv,.refl _ _⟩,el,tr,eq,atb,letter,
    cut,approxTrans du eb,nb,co,bo,no⟩

theorem advance (f : Frame g h n m x z y l r) (c : g.Down) (a : Mark x z t k) :
    ∃ d e u v p i w b o, Layers g n x d ∧ Layers g n z e ∧
      Frame g h n m d e r v v ∧ Approx e l ∧ Travel g n t u ∧ raw u = e ∧
      At u p w ∧ k ∈ w ∧ Cut p i e b ∧ Approx d b ∧ (¬ Sync b e) ∧
      Cut p i r o ∧ Approx b o ∧ (¬ Sync o r) := by
  obtain ⟨e,pe,el,_⟩ := f.upper.copy c f.top
  obtain ⟨d,w⟩ := via f c a pe el
  exact ⟨d,e,w⟩

structure Point (g h : Rule) (n m : Nat) (x z y : Tm) (p : Addr) (i : Nat) : Prop where
  paths : ∃ w, Frame g h n m x z y w w
  selected : ∃ b o, Cut p i z b ∧ Approx x b ∧ (¬ Sync b z) ∧
    Cut p i y o ∧ Approx b o ∧ (¬ Sync o y)

theorem Point.interval (f : Point g h n m x z y p i) :
    Approx x z ∧ Approx z y ∧ ¬ H x z ∧ H x y ∧ ¬ H y z := by
  obtain ⟨_,k⟩ := f.paths
  have e := k.lower.path.red.eqH.trans k.upper.path.red.eqH.symm
  exact ⟨k.middle,k.top,k.strict,e,fun t => k.strict (e.trans t)⟩

/-- The next selected letter is a descendant of the single letter
    at p, including the case in which its binder is contracted. -/
def Link (g : Rule) (n : Nat) (x z y : Tm) (p : Addr) (d e r : Tm) (q : Addr) :=
  Layers g n x d ∧ Layers g n z e ∧ Layers g n y r ∧
  ∃ t u w, raw t = z ∧ raw u = e ∧ At t p [[]] ∧
    (∀ j w, At t j w → [] ∈ w → j = p) ∧ Travel g n t u ∧ At u q w ∧ [] ∈ w

theorem Point.next (f : Point g h n m x z y p i) (c : g.Down) :
    ∃ d e r q j, Point g h n m d e r q j ∧ Link g n x z y p d e r q ∧ Layers h m x r := by
  obtain ⟨w,f'⟩ := f.paths
  obtain ⟨_,_,cut,m,v,_⟩ := f.selected
  obtain ⟨_,u,a,l,r⟩ := cut.mark
  obtain ⟨_,_,_,_,_,_,_,_,_,d,e,y,k,t,b,i,j,w⟩ := advance f' c
    (k := []) ⟨u,by rwa [a],by rwa [a]⟩
  exact ⟨_,_,_,_,_,⟨⟨_,y⟩,_,_,w⟩,⟨d,e,f'.upper,_,_,_,u,b,l,r,t,i,j⟩,f'.lower⟩

end RangeH.Marks.Clock.TwoEvent.Track
