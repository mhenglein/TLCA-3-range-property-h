import extension.IdentityRuns

/- The same extraction argument applies at either end of the
   diagram. For each failure the two runs share event positions. -/
namespace RangeH.Marks.Clock
open L Frontier Events

variable {i j k n d : Nat} {x y a b : Tm}

theorem Turns.reflect (l : Approx x y) (s : Sol x)
    (p : Turns i x a) (q : Turns i y b) (w : Sync a b) : Sync x y := by
  induction p generalizing y with
  | nil => cases q; exact w
  | next h _ ih =>
    cases q with | next t q =>
    obtain ⟨_,d,e,f⟩ := h.matching l s
    cases d.unique t
    exact f (ih e (s.fwd h.red) q w)

theorem Turns.inside (p : Turns k x y) (h : Inside a x) : Inside a y := by
  induction p with
  | nil => exact h
  | next p _ i => exact i (h.next p)

theorem Turns.between {t : Tm} (s : Sol x) (p : Turns k x a) (q : Turns k y b)
    (l : Approx x t) (r : Approx t y) :
    ∃ u, Turns k t u ∧ Approx a u ∧ Approx u b := by
  induction p generalizing y t with
  | nil => cases q; exact ⟨_,.nil _,l,r⟩
  | next h _ ih =>
    cases q with | next v q =>
    obtain ⟨_,d,i,_⟩ := h.matching l s
    obtain ⟨_,f,j,_⟩ := d.matching r (l.sol s)
    cases f.unique v
    obtain ⟨_,g,w,z⟩ := ih (s.fwd h.red) q i j
    exact ⟨_,.next d g,w,z⟩

namespace Events

theorem identical (x : L) : Link Eq x x := by
  induction x with
  | v => exact .var _ rfl
  | ap _ _ _ i j => exact .app rfl i j
  | lam _ c _ i =>
    have e : Allows Eq c := by rintro _ _ rfl; rfl
    exact .abs ⟨rfl,e⟩ i

end Events

inductive Aim where
  | equal
  | source
  | target
  | interval

namespace Aim

def agrees (c : Aim) (x y a b : Tm) : Prop :=
  match c with
  | equal => H x y
  | source => Sync x y
  | target => Sync b a
  | interval => ∀ t, Approx b t → Approx t a → H b t

variable {c : Aim} {u v g h x' y' a' b' : Tm}

theorem undo (l : Approx x y) (s : Sol x) (i : Turns k x u) (j : Turns k y v)
    (r : Approx b a) (t : Sol b) (f : Turns n a g) (e : Turns n b h)
    (w : c.agrees u v g h) : c.agrees x y a b := by
  cases c with
  | equal => exact i.red.eqH.trans (H.trans w j.red.eqH.symm)
  | source => exact Turns.reflect l s i j w
  | target => exact Turns.reflect r t e f w
  | interval =>
    intro z p q
    obtain ⟨_,d,i,j⟩ := Turns.between t e f p q
    exact e.red.eqH.trans ((w _ i j).trans d.red.eqH.symm)

theorem abs (s : Sol (.lam b)) (w : c.agrees x y a b) (l : Approx x y) (r : Approx b a) :
    c.agrees (.lam x) (.lam y) (.lam a) (.lam b) := by
  cases c with
  | equal => exact H.abs w
  | source => exact Sync.abs w l
  | target => exact Sync.abs w r
  | interval =>
    intro t p q
    have e := p.sol s
    cases p with
    | erase d => exact (d s).elim
    | abs l =>
      cases q with
      | erase d => exact (d e).elim
      | abs r => exact .abs (w _ l r)

theorem app (s : Sol (.ap b b')) (w : c.agrees x y a b) (l : Approx x y) (r : Approx b a)
    (w' : c.agrees x' y' a' b') (l' : Approx x' y') (r' : Approx b' a') :
    c.agrees (.ap x x') (.ap y y') (.ap a a') (.ap b b') := by
  cases c with
  | equal => exact H.app w w'
  | source => exact Sync.app w l w' l'
  | target => exact Sync.app w r w' r'
  | interval =>
    intro t p q
    have e := p.sol s
    cases p with
    | erase d => exact (d s).elim
    | app l m =>
      cases q with
      | erase d => exact (d e).elim
      | app r n => exact .app (w _ l r) (w' _ m n)

theorem live {c : Aim} (p : Red x a) (q : Red y b) (r : Approx b a) (e : ¬ c.agrees x y a b) :
    Sol x := by
  apply Classical.byContradiction
  intro h
  have i : ¬ Sol a := fun s => h (s.back p)
  have j : ¬ Sol b := fun s => i (r.sol s)
  have u : Sync x y := ⟨0,.erase h (fun _ t => j (t.fwd q))⟩
  apply e
  cases c with
  | equal => exact u.eqH
  | source => exact u
  | target => exact ⟨0,.erase j (fun _ => i)⟩
  | interval => exact fun _ _ t => (H.toBot j).trans (H.toBot (fun e => i (t.sol e))).symm

end Aim

namespace Events
variable {x y a b : L} {m : Nat} {c : Aim}

theorem childrenOf {R : Rank → Rank → Prop} {u v : Tm} (l : Link Eq x y) (s : Sol x.raw)
    (i : Inside u x.raw) (j : Inside v y.raw)
    (a' : Split n x a) (b' : Split n y b) (r : Link R b a)
    (h : ∀ f g a b, Move m f x → Inside u f.raw → Inside v g.raw →
      Link Eq f g → Flow n f a → Flow n g b → Link R b a →
      c.agrees f.raw g.raw a.raw b.raw) : c.agrees x.raw y.raw a.raw b.raw := by
  have sb := (l.raw.sol s).fwd b'.1.raw
  cases l with
  | erase e => exact (e s).elim
  | var =>
    rw [a'.1.atVar,b'.1.atVar]
    cases c with
    | equal => exact H.refl _
    | source | target => exact Sync.refl _
    | interval =>
      intro _ l _
      cases l with
      | erase d => exact (d (.var _ _)).elim
      | var => exact .refl _
  | abs _ z =>
    obtain ⟨_,rfl,g⟩ := a'.1.abs
    obtain ⟨_,rfl,t⟩ := b'.1.abs
    cases r with
    | erase l => exact (l sb).elim
    | abs _ e => exact Aim.abs sb (h _ _ _ _ (.under ..) i.under j.under z g t e) z.raw e.raw
  | app _ z w =>
    obtain ⟨_,_,rfl,f,k⟩ := a'.2 rfl
    obtain ⟨_,_,rfl,g,t⟩ := b'.2 rfl
    cases r with
    | erase d => exact (d sb).elim
    | app _ e b =>
      exact Aim.app sb (h _ _ _ _ (.left ..) i.left j.left z f g e) z.raw e.raw
        (h _ _ _ _ (.right ..) i.right j.right w k t b) w.raw b.raw

theorem children {u v : Tm} (l : Link Eq x y) (s : Sol x.raw)
    (i : Inside u x.raw) (j : Inside v y.raw)
    (a' : Split n x a) (b' : Split n y b) (r : Link (Skew d) b a)
    (h : ∀ f g a b, Move m f x → Inside u f.raw → Inside v g.raw →
      Link Eq f g → Flow n f a → Flow n g b → Link (Skew d) b a →
      c.agrees f.raw g.raw a.raw b.raw) : c.agrees x.raw y.raw a.raw b.raw :=
  childrenOf l s i j a' b' r h

end Events

/-- Common to all four failures. On the bottom of the diagram,
    the two lists alternate component by component. -/
def Witness (c : Aim) (k : Nat) (x y : Tm) :=
  ∃ u v a b p s t, Inside x u ∧ Inside y v ∧ Approx u v ∧
    Red u a ∧ Red v b ∧ Approx b a ∧ (¬ c.agrees u v a b) ∧ Sol u ∧
    Sequence (k+1) u v p s t ∧ ProperRun (k+1) u p s ∧ ProperRun (k+1) v p t

namespace Events
variable {x y a b : L} {c : Aim}

theorem extract (l : Link Eq x y) (i : Flow n x a) (j : Flow n y b)
    (r : Link (Skew d) b a) (ne : ¬ c.agrees x.raw y.raw a.raw b.raw) (k : Nat) :
    Witness c k x.raw y.raw := by
  let m := 2*(n+(k+1)*d)+1
  have aux (t : L) (w : Acc (Relation.TransGen (Hop m)) t) (f : Inside x.raw t.raw) :
      ∀ ⦃u a b⦄, Inside y.raw u.raw → Link Eq t u → Flow n t a → Flow n u b →
        Link (Skew d) b a → (¬ c.agrees t.raw u.raw a.raw b.raw) → Witness c k x.raw y.raw := by
    induction w with
    | intro t _ ih =>
      intro u a b g z p q e bad
      have s := Aim.live p.raw q.raw e.raw bad
      have sy := z.raw.sol s
      have sb := sy.fwd q.raw
      obtain ⟨rs,v⟩ := runExists s
      obtain ⟨ps,o⟩ := runExists sb
      obtain ⟨qs,h,both⟩ := e.run (skewStable d) sb o
      apply Classical.byContradiction
      intro no
      suffices cut : NoCut n d ps.length t u a b
          (fun i => i ≤ rs.length ∧ Reach m t i) by
        obtain ⟨_,seq,pick⟩ := together z s p q e v o k cut (select v m)
        exact no ⟨_,_,_,_,_,_,_,f,g,z.raw,p.raw,q.raw,e.raw,bad,s,seq,seq.proper s pick⟩
      intro i j le ⟨pos,src⟩ a' b' upper
      have left := reached v pos
      have right := reached (z.equalRun s v) pos
      apply bad
      apply Aim.undo z.raw s left right e.raw sb
        (reached h (Nat.le_trans le (Nat.le_of_eq (ends both)))) (reached o le)
      apply children (m := m) (compare stableEq z s v pos).1 (s.fwd left.red)
        (left.inside f) (right.inside g) a' b' upper
      intro a b x' y' mv w t' k' l' p' q'
      apply Classical.byContradiction
      intro err
      apply no
      apply ih a _ w t' k' l' p' q' err
      rcases src with eq|path
      · rw [← eq] at mv
        exact .single (hop mv)
      exact (Relation.TransGen.single (hop mv)).trans path
  exact aux _ (Acc.transGen (accessible m x)) (.refl _) (.refl _) l i j r ne

end Events

theorem Witness.unbounded {c} (h : ∀ k, Witness c k x y) : ¬ (ChainBound x ∨ ChainBound y) := by
  rintro (⟨k,l⟩|⟨k,l⟩)
  · obtain ⟨_,_,_,_,_,_,_,f,_,_,_,_,_,_,s,_,d,_⟩ := h k
    exact l _ f s _ _ d
  obtain ⟨_,_,_,_,_,_,_,_,g,r,_,_,_,_,s,_,_,d⟩ := h k
  exact l _ g (r.sol s) _ _ d

theorem orderedCriterion (l : Approx x y) (r : Below y x) (b : ChainBound x ∨ ChainBound y) :
    Sync x y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨n,d,w,a,b',i,j,q⟩ := plainReturn l r
  have h : ¬ Aim.source.agrees (mark x).raw (mark y).raw a.raw b'.raw := by
    simpa only [Aim.agrees,rawMark]
  exact Witness.unbounded (extract w i j q h) (by simpa only [rawMark])

theorem strictSequences (l : Approx x y) (r : Below y x) (e : ¬ H x y) (k : Nat) :
    ∃ a b p s t, Inside x a ∧ Inside y b ∧ Approx a b ∧ Below b a ∧
      (¬ H a b) ∧ Sol a ∧ Sequence (k+1) a b p s t ∧
        ProperRun (k+1) a p s ∧ ProperRun (k+1) b p t := by
  obtain ⟨n,d,w,a,b',i,j,q⟩ := plainReturn l r
  have h : ¬ Aim.equal.agrees (mark x).raw (mark y).raw a.raw b'.raw := by
    simpa only [Aim.agrees,rawMark]
  obtain ⟨_,_,_,_,_,_,_,f,g,z,p,u,t,k'⟩ := extract w i j q h k
  rw [rawMark] at f g
  exact ⟨_,_,_,_,_,f,g,z,Directed.below ⟨_,_,u,p,t⟩,k'⟩

theorem strictSequencesOfBelow (l : Below x y) (r : Below y x) (e : ¬ H x y) :
    ∃ u v, Red x u ∧ Red y v ∧ Approx u v ∧ ∀ k,
      ∃ a b p s t, Inside u a ∧ Inside v b ∧ Approx a b ∧ Below b a ∧
        (¬ H a b) ∧ Sol a ∧ Sequence (k+1) a b p s t ∧
          ProperRun (k+1) a p s ∧ ProperRun (k+1) b p t := by
  obtain ⟨_,_,p,q,h⟩ := l.directed
  exact ⟨_,_,p,q,h,strictSequences h ((Below.congr q.eqH p.eqH).mp r)
    (fun d => e (p.eqH.trans (d.trans q.eqH.symm)))⟩

/-- A bound at either of the two starting points also suffices for
    agreement at the far end of the diagram. -/
theorem ChainBound.targets {x y a b : L} (l : Link Eq x y) (i : Flow n x a) (j : Flow n y b)
    (r : Link (Skew d) b a) (h : ChainBound x.raw ∨ ChainBound y.raw) : Sync b.raw a.raw := by
  apply Classical.byContradiction
  intro ne
  exact Witness.unbounded (extract (c := .target) l i j r ne) h

theorem ChainBound.agree (h : ChainBound x) (p : Red x a) (q : Red x b)
    (l : Approx b a) : Sync b a := by
  obtain ⟨i,t,g,rfl⟩ := Flow.label p (mark x) (rawMark _)
  obtain ⟨j,u,f,rfl⟩ := Flow.label q (mark x) (rawMark _)
  obtain ⟨d,e⟩ := linkPlain l (f.plain (plainMark _)) (g.plain (plainMark _))
  exact ChainBound.targets (identical (mark x)) (g.mono (Nat.le_max_left i j))
    (f.mono (Nat.le_max_right i j)) e (.inl (by simpa only [rawMark]))

/-- No restriction on a comparison certificate or on the other term. -/
theorem ChainBound.separate (h : ChainBound x) (p : Below x y) (q : Below y x) : H x y := by
  obtain ⟨_,_,_,r,t,u,l,k⟩ := sandwich p q
  exact r.eqH.trans (((h.agree u r (approxTrans l k)).interval l k).eqH.trans t.eqH.symm)

def Tied (x : Tm) := ∃ y, Below x y ∧ Below y x ∧ ¬ H x y

theorem Tied.congr (p : Tied x) (h : H x a) : Tied a := by
  obtain ⟨_,l,r,e⟩ := p
  exact ⟨_,(Below.eq h.symm).trans l,r.trans (.eq h),fun k => e (h.trans k)⟩

theorem Tied.live (p : Tied x) : Sol x := by
  obtain ⟨_,_,l,e⟩ := p
  exact Classical.byContradiction fun z => e (.uns z (fun h => z (belowSol l h)))

theorem Tied.noBound (p : Tied x) : ¬ ChainBound x := by
  obtain ⟨_,l,r,e⟩ := p
  exact fun h => e (h.separate l r)

theorem intervalFailure {u v a b : Tm} (l : Approx u v) (i : Red u a) (j : Red v b)
    (r : Approx b a) (e : ¬ Aim.interval.agrees u v a b) : Tied u := by
  have ub := Directed.below ⟨_,_,.refl _,.refl _,l⟩
  have w : Below u b := ub.trans (.eq j.eqH)
  have bu : Below b u := Directed.below ⟨_,_,.refl _,i,r⟩
  by_cases d : H u b
  · apply Classical.byContradiction
    intro no
    apply e
    intro m g k'
    have l' := Directed.below ⟨_,_,.refl _,.refl _,g⟩
    have r' := Directed.below ⟨_,_,.refl _,i,k'⟩
    apply d.symm.trans
    exact Classical.byContradiction fun v => no ⟨_,w.trans l',r',v⟩
  exact ⟨_,w,bu,d⟩

theorem Witness.tied (h : Witness .interval k x y) :
    ∃ t p s, Inside x t ∧ Tied t ∧ ProperRun (k+1) t p s := by
  obtain ⟨u,v,a,b,p,s,t,f,_,l,i,j,r,e,_,_,z,_⟩ := h
  exact ⟨u,p,s,f,intervalFailure l i j r e,z⟩

/-- Retain the strict inequality with a structural intermediate,
    so that the conclusion can be applied again at the selected term. -/
theorem Tied.next (h : Tied x) (k : Nat) :
    ∃ t p s, Inside x t ∧ Tied t ∧ ProperRun (k+1) t p s := by
  obtain ⟨_,l,r,e⟩ := h
  obtain ⟨_,_,_,f,g,w,i,j⟩ := sandwich l r
  obtain ⟨m,t,a,eq⟩ := Flow.label w (mark x) (rawMark _)
  obtain ⟨n,u,b,eq'⟩ := Flow.label f (mark x) (rawMark _)
  rw [← eq] at j
  rw [← eq'] at i
  obtain ⟨d,z⟩ := linkPlain (approxTrans i j) (b.plain (plainMark _)) (a.plain (plainMark _))
  have ne : ¬ Aim.interval.agrees (mark x).raw (mark x).raw t.raw u.raw := by
    intro m
    have p := m _ i j
    rw [eq'] at p
    exact e (f.eqH.trans (p.trans g.eqH.symm))
  have v := (extract (identical (mark x)) (a.mono (Nat.le_max_left m n))
    (b.mono (Nat.le_max_right m n)) z ne k).tied
  rwa [rawMark] at v

/-- This applies to any representative of either class, before taking
    any reducts to obtain a structural comparison. -/
theorem orderedRuns (p : Below x y) (q : Below y x) (ne : ¬ H x y) (e : H x a) (k : Nat) :
    ∃ t f g, Inside a t ∧ Sol t ∧ Tied t ∧ ProperRun (k+1) t f g := by
  obtain ⟨_,_,_,w,h,r⟩ := (Tied.congr ⟨_,p,q,ne⟩ e).next k
  exact ⟨_,_,_,w,h.live,h,r⟩

end RangeH.Marks.Clock
