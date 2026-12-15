import extension.TwoEventGrid

/- Keep the shared words when one fork is passed to the next.
   At every row the middle is still a reduct of the given middle. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Grid
open Frontier

variable {x y z u t a b : L} {R S : Word → Word → Prop} {P Q : List Word}

def lower (w : Word) := w.flatMap (side false)
def upper (w : Word) := w.flatMap (side true)
def Across (R : Word → Word → Prop) (p q : Word) := R (lower p) (upper q)

def Extend (R : Word → Word → Prop) (p q : Word) :=
  R (lower p) (upper p) ∧ R (lower q) (upper q) ∧ upper p = lower q

private theorem ticks (p b c) :
    (tick c p).log.flatMap (side b) = (tick c (base (p.log.flatMap (side b)))).log := by
  cases c <;> simp [tick,base,plain b 0 (by decide),plain b 1 (by decide),
    plain b 2 (by decide),plain b 3 (by decide)]

theorem acrossClosed (e : ClosedUnder R) : ClosedUnder (Across R) := by
  refine ⟨e.empty,?_,?_⟩
  · intro a b x y h k
    simp only [Across,lower,upper,List.flatMap_append]
    exact e.append h k
  intro p q h c
  simp only [Across,lower,upper,ticks]
  exact e.bracket (p := base (lower p.log)) (q := base (upper q.log)) h c

theorem extendClosed (e : ClosedUnder R) : ClosedUnder (Extend R) := by
  refine ⟨⟨e.empty,e.empty,rfl⟩,?_,?_⟩
  · rintro a b x y ⟨i,j,k⟩ ⟨o,p,q⟩
    simp only [Extend,lower,upper,List.flatMap_append]
    exact ⟨e.append i o,e.append j p,congr (congrArg List.append k) q⟩
  rintro p q ⟨i,j,k⟩ c
  simp only [Extend,lower,upper,ticks]
  exact ⟨e.bracket i c,e.bracket j c,by unfold upper lower at k; rw [k]⟩

private theorem atSource (l : Match R x y) (f : Match (Copies false) t x)
    (g : Match (Copies true) t y) : Match (Across R) t t := by
  induction l generalizing t with
  | erase h => exact .erase (fun k => h (f.raw.sol k))
  | var _ e =>
    cases f with
    | erase h => exact .erase h
    | var _ a =>
      cases g with
      | erase h => exact .erase h
      | var _ b => exact .var _ (by unfold Across lower upper; rw [a,b]; exact e)
  | abs e _ i =>
    cases f with
    | erase h => exact .erase h
    | abs a w =>
      cases g with
      | erase h => exact .erase h
      | abs b v => exact .abs (by unfold Across lower upper; rw [a,b]; exact e) (i w v)
  | app e _ _ i j =>
    cases f with
    | erase h => exact .erase h
    | app a w z =>
      cases g with
      | erase h => exact .erase h
      | app b v s =>
        exact .app (by unfold Across lower upper; rw [a,b]; exact e) (i w v) (j z s)

private theorem transport (e : ClosedUnder R) (r : Match R x x) (p : Trip P x y) :
    Match R y y := by
  have one {x y} (p : Batch P x y) (r : Match R x x) : Match R y y := by
    have dead {x y} (l : Batch P x y) (s : ¬ Sol x.raw) :
        Match R y y := .erase fun h => s (h.back l.raw.red)
    induction p with
    | var => exact r
    | abs w i =>
      cases r with
      | erase h => exact dead (.abs w) h
      | abs a b => exact .abs a (i b)
    | app w z i j =>
      cases r with
      | erase h => exact dead (.app w z) h
      | app a b c => exact .app a (i b) (j c)
    | beta o w z i j =>
      cases r with
      | erase h => exact dead (.beta o w z) h
      | app a b c =>
        cases b with
        | erase h => exact dead (.beta o w z) (fun k => h k.left)
        | abs l f => exact .fired e a l (i f) (j c)
  induction p with
  | refl => exact r
  | step h _ i => exact i (one h r)

private theorem stitch (l : Match (Reads (side true) (side false)) x y)
    (p : Match (Across R) x x) (q : Match (Across R) y y) : Match (Extend R) x y := by
  induction l with
  | erase h => exact .erase h
  | var i e =>
    cases p with
    | erase h => exact .erase h
    | var _ a =>
      cases q with
      | erase h => exact .erase h
      | var _ b => exact .var _ ⟨a,b,e⟩
  | abs e h i =>
    cases p with
    | erase d => exact .erase d
    | abs a s =>
      cases q with
      | erase d => exact .erase (fun k => d ((Shape.abs h.raw).sol k))
      | abs b t => exact .abs ⟨a,b,e⟩ (i s t)
  | app e h k i j =>
    cases p with
    | erase d => exact .erase d
    | app a s u =>
      cases q with
      | erase d => exact .erase (fun w => d ((Shape.app h.raw k.raw).sol w))
      | app b t v => exact .app ⟨a,b,e⟩ (i s t) (j u v)

theorem Row.advance (h : Row x y z a b t) (e : ClosedUnder R) (l : Match R x y) :
    Match (Extend R) b a := by
  have d := atSource l h.oldLeft h.oldRight
  obtain ⟨_,_,p,q⟩ := h.paths
  exact stitch h.matches (transport (acrossClosed e) d q) (transport (acrossClosed e) d p)

/-- A paired address whose ancestors, including the node itself,
    are live in the lower term. -/
inductive Seen : L → L → Word → Word → Prop where
  | var (p q : Label) (i : Nat) : Seen (.v p i) (.v q i) p.log q.log
  | abs (p q : Label) (x y : L) : Sol (.lam x.raw) → Seen (.lam p x) (.lam q y) p.log q.log
  | app (p q : Label) (x y a b : L) :
      Sol (.ap x.raw a.raw) → Seen (.ap p x a) (.ap q y b) p.log q.log
  | under {p q : Label} {x y : L} {v w : Word} :
      Sol (.lam x.raw) → Seen x y v w → Seen (.lam p x) (.lam q y) v w
  | left {p q : Label} {x y a b : L} {v w : Word} :
      Sol (.ap x.raw a.raw) → Seen x y v w → Seen (.ap p x a) (.ap q y b) v w
  | right {p q : Label} {x y a b : L} {v w : Word} :
      Sol (.ap x.raw a.raw) → Seen a b v w → Seen (.ap p x a) (.ap q y b) v w

private theorem witness (l : Match R x y) (e : ¬ Match S x y) :
    ∃ p q, Seen x y p q ∧ R p q ∧ ¬ S p q := by
  induction l with
  | erase h => exact (e (.erase h)).elim
  | var i r => exact ⟨_,_,.var _ _ _,r,fun s => e (.var _ s)⟩
  | @abs p q x y r _ i =>
    have k : Sol (Tm.lam x.raw) := Classical.byContradiction fun g => e (.erase g)
    by_cases v : S p.log q.log
    · obtain ⟨_,_,u,w,z⟩ := i fun m => e (.abs v m)
      exact ⟨_,_,.under k u,w,z⟩
    exact ⟨_,_,.abs _ _ _ _ k,r,v⟩
  | @app p q x y a b r _ _ i j =>
    have k : Sol (Tm.ap x.raw a.raw) := Classical.byContradiction fun g => e (.erase g)
    by_cases v : S p.log q.log
    · by_cases t : Match S x y
      · obtain ⟨_,_,u,w,z⟩ := j fun m => e (.app v t m)
        exact ⟨_,_,.right k u,w,z⟩
      obtain ⟨_,_,u,w,z⟩ := i t
      exact ⟨_,_,.left k u,w,z⟩
    exact ⟨_,_,.app _ _ _ _ _ _ k,r,v⟩

private theorem restrict (l : Match Eq u x) (e : Match R x y) : Match R u y := by
  induction l generalizing y with
  | erase h => exact .erase h
  | var _ r =>
    cases e with
    | erase h => exact (h (.var _ _)).elim
    | var _ g => exact .var _ (r.symm ▸ g)
  | abs r h i =>
    cases e with
    | erase g => exact .erase (fun t => g ((Shape.abs h.raw).sol t))
    | abs g j => exact .abs (r.symm ▸ g) (i j)
  | app r h k i j =>
    cases e with
    | erase g => exact .erase (fun t => g ((Shape.app h.raw k.raw).sol t))
    | app g m n => exact .app (r.symm ▸ g) (i m) (j n)

def Test (R : Word → Word → Prop) (x y : L) :=
  ∀ u, Match Eq u x → Sync u.raw x.raw → ∀ k, 1 ≤ k 2 →
    ∃ p q, Seen u y p q ∧ Extend R p q ∧
      cost k (lower p) + cost k (upper q) < 2 * cost k (upper p)

private theorem diagonal (x : L) : Match Eq x x := by
  induction x with
  | v => exact .var _ rfl
  | lam _ _ i => exact .abs rfl i
  | ap _ _ _ i j => exact .app rfl i j

theorem test (l : Match (Extend R) x y) (p : Trip P t x) (q : Trip Q t y)
    (e : ¬ Sync x.raw y.raw) : Test R x y := by
  intro u h j k s
  have bad : ¬ Match (Blend (fee k false) (fee k true)) u y := by
    have d : 1 ≤ fee k false 2 := by simpa [fee,side,cost]
    exact fun r => e (convex (common k) d (diagonal t) q p h j r).2
  obtain ⟨v,w,i,m,o⟩ := witness (restrict h l) bad
  refine ⟨_,_,i,m,?_⟩
  apply Nat.lt_of_not_ge
  intro z
  apply o
  unfold Blend
  simp only [total]
  exact ⟨congrArg (cost k) m.2.2,z⟩

def Window (R : Word → Word → Prop) : Nat → Word → Word → Prop
  | 0 => R
  | n+1 => Extend (Window R n)

theorem windowClosed (e : ClosedUnder R) (n) : ClosedUnder (Window R n) := by
  induction n with
  | zero => exact e
  | succ _ i => exact extendClosed i

/-- A new row records actual commuting residuals and carries
    the same middle through a finite reduction. -/
inductive Rows : Nat → L → L → Tm → L → L → Tm → Prop where
  | start (x y : L) (m : Tm) : Rows 0 x y m x y m
  | next {n : Nat} {u v x y z a b t : L} {m j k : Tm} {P Q : List Word} :
      Rows n u v m x y j → Trip P x z → Trip Q y z → Row x y z a b t →
      Red j k → Approx b.raw k → Approx k a.raw → Rows (n+1) u v m b a k

variable {m : Tm}

theorem windows (e : ClosedUnder R) (r : Match R x y) (p : Trip P t x) (q : Trip Q t y)
    (l : Approx x.raw m) (h : Approx m y.raw) (d : ¬ H x.raw m) (n : Nat) :
    ∃ b a k, Rows (n+1) x y m b a k ∧ Red x.raw b.raw ∧ Red m k ∧
      Approx b.raw k ∧ Approx k a.raw ∧ (¬ H b.raw k) ∧
      Match (Window R (n+1)) b a ∧ Test (Window R n) b a := by
  have aux (n : Nat) :
      ∃ b a k s P Q, Rows n x y m b a k ∧ Red x.raw b.raw ∧ Red m k ∧
        Approx b.raw k ∧ Approx k a.raw ∧ (¬ H b.raw k) ∧
        Match (Window R n) b a ∧ Trip P s b ∧ Trip Q s a := by
    induction n with
    | zero => exact ⟨_,_,_,_,_,_,.start ..,.refl _,.refl _,l,h,d,r,p,q⟩
    | succ n i =>
      obtain ⟨v,w,j,_,_,_,i,u,g,vj,jw,bad,o,f,c⟩ := i
      obtain ⟨z,f',c'⟩ := f.square c
      obtain ⟨a,b,t,row⟩ := row o.raw f' c'
      obtain ⟨_,step,k,k'⟩ := row.between j vj jw
      obtain ⟨_,_,right,left⟩ := row.paths
      have reduct := left.raw
      rw [row.source] at reduct
      exact ⟨_,_,_,_,_,_,.next i f' c' row step k k',u.trans reduct,g.trans step,k,k',
        fun h => bad (reduct.eqH.trans (h.trans step.eqH.symm)),
        row.advance (windowClosed e n) o,left,right⟩
  obtain ⟨b,a,k,_,_,_,i,f,g,u,v,w,s,l,r⟩ := aux (n+1)
  exact ⟨b,a,k,i,f,g,u,v,w,s,test s l r (fun h => w (h.interval u v).eqH)⟩

end RangeH.Marks.Clock.TwoEvent.History.Grid
