import extension.PureCriterion

/- The two endpoints now come from a single deterministic run.
   Only reductions inside the two children may be taken on each
   side before comparing their results structurally. -/
namespace RangeH.Marks.Clock
open Frontier Tm

variable {x y z : Tm} {k l i : Nat} {p : Nat → Nat} {s : Nat → Tm}

def argumentOf : Tm → Tm
  | ap _ a => a
  | x => x

def FlatParts (x y : Tm) :=
  OneClass (operatorOf x) (operatorOf y) ∧ OneClass (argumentOf x) (argumentOf y)

theorem Parts.below (e : Parts x y) : Below x y := by
  obtain ⟨_,_,_,_,rfl,rfl,f,a⟩ := e
  exact f.app a

theorem FlatParts.agree (h : FlatParts x y) (l : Parts x z) (r : Parts z y) : H x z := by
  obtain ⟨_,_,_,_,rfl,rfl,p,q⟩ := l
  obtain ⟨_,_,_,_,e,rfl,a,b⟩ := r
  cases e
  exact .app (h.1 _ p a) (h.2 _ q b)

theorem Crosses.edge (d : Crosses k x p s) (w : OrderedRun k x p s) (e : i < k) :
    ∃ z, (∃ t, Turn z t) ∧ Bridge (s i) z (s (i+1)) ∧ ¬ H (s i) z := by
  obtain ⟨_,_,ne,_,a⟩ := d
  obtain ⟨_,_,z,t,j,l⟩ := a i e
  have p := (w.source i (Nat.le_of_lt e)).1.red.eqH
  exact ⟨z,j,l,fun h => ne (p.trans (h.trans t.red.eqH.symm))⟩

theorem Crosses.changes (d : Crosses k x p s) (w : OrderedRun k x p s) (e : i < k) :
    ¬ FlatParts (s i) (s (i+1)) := by
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,_,l,r⟩,ne⟩ := d.edge w e
  exact fun f => ne (f.agree l r)

/-- It suffices to find a single adjacent pair where both component
    intervals collapse in each sufficiently long selection. -/
def ComponentBound (x : Tm) :=
  ∃ k, 0 < k ∧ ∀ u, Inside x u → Sol u → ∀ p s l, PureRun k l u p s →
    ∃ i, i < k ∧ FlatParts (s i) (s (i+1))

theorem PureBound.components (h : PureBound x) : ComponentBound x := by
  obtain ⟨_,k,a⟩ := h
  exact ⟨_,k,fun _ i t _ _ _ w => (a _ i t _ _ _ w).elim⟩

theorem ComponentBound.separate (h : ComponentBound x) (p : Below x y) (q : Below y x) : H x y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,k,a⟩ := h
  obtain ⟨_,_,_,_,i,t,d,w⟩ := Tied.crosses ⟨_,p,q,ne⟩ k
  obtain ⟨_,e,f⟩ := a _ i t.live _ _ _ w
  exact d.changes w.2.1.1 e f

def CallIntervals :=
  ∀ x y z a b n, Sol x → Sol y → (∃ u, Turn x u) → (∃ u, Turn y u) →
    (∃ u, Turn z u) → 0 < n → (Turns n x y ∨ Turns n y x) →
    Red x b → Separate Red x b → Red y a → Separate Red y a →
    Approx b z → Approx z a → H x z

theorem callIntervalCriterion : AntisymmetricH ↔ CallIntervals := by
  constructor
  · intro h x y z a b n _ _ _ _ _ _ move i _ j _ l r
    have eq : H x y := move.elim (fun w => w.red.eqH) (fun w => w.red.eqH.symm)
    exact i.eqH.trans (intervalCriterion.mp h b z a l r (i.eqH.symm.trans (eq.trans j.eqH)))
  intro h x y p q
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,m,s,_,_,t,d,w⟩ := Tied.crosses ⟨_,p,q,ne⟩ (Nat.zero_lt_succ 0)
  have o := w.2.1.1
  obtain ⟨_,fire,⟨b',a',r,sep,u,sep',l,a,_⟩,bad⟩ := d.edge o (Nat.zero_lt_succ 0)
  obtain ⟨i,first⟩ := o.source 0 (by decide)
  obtain ⟨j,last⟩ := o.source 1 (by decide)
  obtain ⟨side,same⟩ := o.order
  have time := same 0 1 (by decide) (by decide)
  have test := fun n => h _ _ _ a' b' n (t.live.fwd i.red) (t.live.fwd j.red) first last fire
  apply bad
  cases side with
  | false =>
    change m 1 < m 0 at time
    exact test _ (Nat.sub_pos_of_lt time) (.inr (j.later i (Nat.le_of_lt time))) r sep u sep' l a
  | true =>
    change m 0 < m 1 at time
    exact test _ (Nat.sub_pos_of_lt time) (.inl (i.later j (Nat.le_of_lt time))) r sep u sep' l a

def HasNormal (x : Tm) := ∃ y, Red x y ∧ OneRedex.Normal y

theorem Crosses.unfinished (d : Crosses k x p s) (w : OrderedRun k x p s) (e : i < k) :
    ¬ (HasNormal (operatorOf (s i)) ∧ HasNormal (argumentOf (s i))) := by
  rintro ⟨⟨_,a,b⟩,_,u,v⟩
  exact d.changes w e ⟨oneClassOfNormal a b,oneClassOfNormal u v⟩

theorem Tied.unfinished (h : Tied x) (hk : 0 < k) :
    ∃ u p s l, Inside x u ∧ Tied u ∧ PureRun k l u p s ∧
      ∀ i, i < k → ¬ (HasNormal (operatorOf (s i)) ∧ HasNormal (argumentOf (s i))) := by
  obtain ⟨_,_,_,_,f,g,d,w⟩ := h.crosses hk
  exact ⟨_,_,_,_,f,g,w,fun _ i => d.unfinished w.2.1.1 i⟩

end RangeH.Marks.Clock
