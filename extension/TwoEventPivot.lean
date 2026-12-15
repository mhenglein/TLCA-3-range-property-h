import extension.TwoEventInsertion

/- Keep the full reduction paths but choose two inner prunings.
   A single variable changes membership in a prescribed set of
   original H-classes. Its copies can be restored one by one. -/
namespace RangeH.Marks.Clock.TwoEvent.Track
open Tm Frontier Words Words.Tree

structure Colour where
  on : Tm → Prop
  congr : ∀ ⦃x y⦄, H x y → (on x ↔ on y)

def singleColour (a : Tm) : Colour where
  on := H a
  congr := by intro x y e; exact ⟨fun h => h.trans e,fun h => h.trans e.symm⟩

variable {P : Tm → Prop} {t u : Tree} {k p : Addr} {i : Nat}

/-- One of the letters in the transition changes the answer, even
    when no single deletion from the unpruned target would do so. -/
theorem toggle (t : Tree) (a : P (erase k t)) (b : ¬ P (raw t)) :
    ∃ p i w l r, At t p w ∧ k ∈ w ∧ Cut p i r l ∧ Approx (erase k t) l ∧
      Approx r (raw t) ∧ P l ∧ ¬ P r := by
  induction t generalizing P with
  | leaf i w =>
    by_cases h : k ∈ w
    · rw [erase,if_pos h] at a
      exact ⟨_,_,_,_,_,.here i w,h,.here _,by rw [erase,if_pos h]; exact .refl _ _,
        .refl _ _,a,b⟩
    exact (b (by simpa [erase,h,raw] using a)).elim
  | abs t ih =>
    obtain ⟨_,_,_,_,_,v,m,e,x,y,l,r⟩ := ih (P := fun x => P (lam x)) a b
    exact ⟨_,_,_,_,_,.under v,m,.under e,.abs x,.abs y,l,r⟩
  | app f x ih jh =>
    by_cases e : P (ap (raw f) (erase k x))
    · obtain ⟨_,_,_,_,_,v,m,h,x,y,l,r⟩ := jh (P := fun t => P (ap (raw f) t)) e b
      exact ⟨_,_,_,_,_,.right v,m,.right _ h,.app (pruning _ _) x,.app (.refl _ _) y,l,r⟩
    obtain ⟨_,_,_,_,_,v,m,h,s,y,l,r⟩ := ih (P := fun t => P (ap t (erase k x))) a e
    exact ⟨_,_,_,_,_,.left v,m,.left _ h,.app s (.refl _ _),.app y (pruning _ _),l,r⟩

variable {c : Colour} {x y z a b l r d e : Tm} {g h : Rule} {n m : Nat}

structure Focus (c : Colour) (x z : Tm) (p : Addr) (i : Nat) : Prop where
  cut : Cut p i z x
  first : c.on x
  last : ¬ c.on z

theorem Focus.strict (f : Focus c x z p i) : ¬ H x z :=
  fun e => f.last ((c.congr e).mp f.first)

theorem Focus.keep (f : Focus c x z p i) (j : Approx z y) :
    ∃ t, Cut p i y t ∧ Approx x t ∧ ¬ Sync t y :=
  f.cut.transfer j fun e => f.strict e.eqH

theorem Focus.live (f : Focus c x z p i) : Live z p :=
  f.cut.live (fun e => f.strict e.eqH)

private theorem commonSmaller (h : Approx x y) : Joint y x x := by
  induction h with
  | erase e => exact .right e
  | var => exact .var _
  | abs _ t => exact .abs t
  | app _ _ t u => exact .app t u

/-- In the interval of a single cut, each proper extension of
    the lower end can be brought back by the very same cut. -/
private theorem meetCut (h : Cut p i z x) (a : Approx y z) :
    Approx y x ∨ ∃ d, Cut p i y d ∧ Common x y d := by
  induction h generalizing y with
  | here =>
    cases a with
    | erase w => exact .inl (.erase w (by simp))
    | var => exact .inr ⟨_,.here _,.refl _ _,blank _,.left not_sol_bot⟩
  | under _ j =>
    cases a with
    | erase w => exact .inl (.erase w (by simp))
    | abs e =>
      rcases j e with w|⟨_,t,u,v,g⟩
      · exact .inl (.abs w)
      exact .inr ⟨_,.under t,.abs u,.abs v,.abs g⟩
  | left _ _ j =>
    cases a with
    | erase w => exact .inl (.erase w (by simp))
    | app e b =>
      rcases j e with w|⟨_,t,u,v,g⟩
      · exact .inl (.app w b)
      exact .inr ⟨_,.left _ t,.app u b,.app v (.refl _ _),.app g (commonSmaller b)⟩
  | right _ _ j =>
    cases a with
    | erase w => exact .inl (.erase w (by simp))
    | app b e =>
      rcases j e with w|⟨_,t,u,v,g⟩
      · exact .inl (.app b w)
      exact .inr ⟨_,.right _ t,.app b u,.app (.refl _ _) v,.app (commonSmaller b) g⟩

theorem Cut.restrict (h : Cut p i z x) (a : Approx x y) (b : Approx y z)
    (k : ¬ Twin x y) : ∃ d, Cut p i y d ∧ Twin x d := by
  obtain ⟨_,t,u,_,g⟩ := (meetCut h b).resolve_left (fun j => k (twinInterval a j (.refl _ _)))
  exact ⟨_,t,twinInterval (jointLower (.refl _ _) a g) u (.refl _ _)⟩

def Sharp (c : Colour) (x z : Tm) :=
  ∀ ⦃y⦄, Approx x y → Approx y z → ¬ Twin y z → c.on y

theorem Focus.sharpen (f : Focus c x z p i) :
    ∃ d e, Twin x d ∧ Approx e z ∧ Focus c d e p i ∧ Sharp c d e := by
  let Q y := Approx x y ∧ Approx y z ∧ ¬ c.on y
  obtain ⟨e,⟨a,b,k⟩,l⟩ :=
    Minimum.chooseNat liveSize Q (a := z) ⟨f.cut.prunes,.refl _ _,f.last⟩
  obtain ⟨d,v,w⟩ := f.cut.restrict a b (fun h => k ((c.congr h.eqH).mp f.first))
  refine ⟨_,_,w,b,⟨v,(c.congr w.eqH).mp f.first,k⟩,?_⟩
  intro y r s j
  apply Classical.byContradiction
  intro t
  have m := l y ⟨approxTrans (forgetTwin w) r,approxTrans s b,t⟩
  exact j ((liveCompare s).resolve_left (Nat.not_lt_of_ge m)).2

structure Band where
  low : Tm
  high : Tm
  pos : Addr
  ix : Nat

def Refines (c : Colour) (x y : Tm) (b : Band) :=
  Approx x b.low ∧ Focus c b.low b.high b.pos b.ix ∧ Approx b.high y

def Through (g : Rule) (n : Nat) (a b : Band) :=
  ∃ d e t u w, Layers g n a.low d ∧ Layers g n a.high e ∧
    Approx d b.low ∧ Approx b.high e ∧ raw t = a.high ∧ raw u = e ∧
    At t a.pos [[]] ∧ (∀ j v, At t j v → [] ∈ v → j = a.pos) ∧
    Travel g n t u ∧ At u b.pos w ∧ [] ∈ w

variable {s v : Band}

theorem Refines.step (f : Refines c x z s) (l : Layers g n z e) (k : g.Down) :
    ∃ d v, Layers g n x d ∧ Refines c d e v ∧ Through g n s v ∧ Sharp c v.low v.high := by
  obtain ⟨_,pe,j,_⟩ := l.copy k f.2.2
  obtain ⟨_,w,b,i,o⟩ := f.2.1.cut.mark
  obtain ⟨u,y,t,r,px,eq⟩ := pe.down (k := []) k w (by rw [b]; exact .refl _ _)
  obtain ⟨d,pd,a,_⟩ := px.copy k f.1
  have g₁ := px.path.red.eqH.trans eq.eqH
  have g₂ := pe.path.red.eqH
  rw [← r] at g₂
  obtain ⟨p,i',_,x',z',tt,m,q,lo,hi,h,v⟩ :=
    toggle (P := c.on) u ((c.congr g₁).mp f.2.1.first)
      (fun h => f.2.1.last ((c.congr g₂).mpr h))
  have yl := approxTrans (forgetTwin eq) lo
  rw [← r] at j
  have f' : Focus c x' z' p i' := ⟨q,h,v⟩
  obtain ⟨l',r',lt,rt,focus,sharp⟩ := f'.sharpen
  have ll := approxTrans yl (forgetTwin lt)
  have rr := approxTrans rt hi
  exact ⟨d,⟨l',r',p,i'⟩,pd,⟨approxTrans a ll,focus,approxTrans rr j⟩,
    ⟨y,_,_,_,_,px,pe,ll,r ▸ rr,w,r,i,o,t,tt,m⟩,sharp⟩

theorem Through.event (l : Through g n s v) (f : Refines c x y v)
    (e : depth s.pos < depth v.pos) :
    ∃ t u, raw t = s.high ∧ Approx v.high (raw u) ∧ At t s.pos [[]] ∧
      Holds [] u v.pos ∧ Event g [] n t u := by
  obtain ⟨_,_,t,u,_,_,_,_,hi,k,r,i,o,a,p,m⟩ := l
  rw [← r] at hi
  have b : Holds [] u v.pos := ⟨f.2.1.live.mono hi,_,p,m⟩
  refine ⟨_,_,k,hi,i,b,(passage a b).resolve_left ?_⟩
  rintro ⟨q,⟨_,_,h,j⟩,w⟩
  rw [o _ _ h j] at w
  exact Nat.not_lt_of_ge w e

end RangeH.Marks.Clock.TwoEvent.Track
