import extension.EventAlignment
import extension.Paired

/- With a rank bound on the events preceding the cut, any defect of
   agreement at a common stage descends to a strict subproblem. -/
namespace RangeH.Marks.Clock
open L Frontier

/-- Expose just the operator's leading lambda and contract the root. -/
inductive Turn : Tm → Tm → Prop where
  | beta (b x) : Turn (.ap (.lam b) x) (inst b x)
  | more {f g a u} : Turn f g → Turn (.ap g a) u → Turn (.ap f a) u

inductive Turns : Nat → Tm → Tm → Prop where
  | nil (t) : Turns 0 t t
  | next {f g h n} : Turn f g → Turns n g h → Turns (n+1) f h

/-- Descend through a constructor or perform one outer contraction. -/
inductive Inside : Tm → Tm → Prop where
  | refl (t) : Inside t t
  | left {t f a} : Inside t (.ap f a) → Inside t f
  | right {t f a} : Inside t (.ap f a) → Inside t a
  | under {t b} : Inside t (.lam b) → Inside t b
  | next {t u v} : Inside t u → Turn u v → Inside t v

variable {x y z t u a b : L} {r q p : Rank} {d n m k : Nat}
  {v w : Tm} {rs : List Rank}

theorem Pop.turn (h : Pop x r y) : Turn x.raw y.raw := by
  induction h with
  | beta => rw [rawFire]; exact .beta _ _
  | more _ _ a b => exact .more a b

theorem Run.turns (h : Run x rs) : ∃ w, Turns rs.length x.raw w := by
  induction h with
  | stop => exact ⟨_,.nil _⟩
  | next p _ i =>
    obtain ⟨_,d⟩ := i
    exact ⟨_,.next p.turn d⟩

theorem Prefix.inside (h : Prefix m k x y) (i : Inside v x.raw) : Inside v y.raw := by
  induction h with
  | nil => exact i
  | next p _ _ ih => exact ih (i.next p.turn)

private def Alike (a b c d : Tm) :=
  ∀ f g : Tm → Tm,
    (∀ ⦃a b c d⦄, Paired a b c d → Paired (f a) (g b) (f c) (g d)) →
      Sync (f c) (g d) → Sync (f a) (g b)

private theorem popAlike {R} (stable : Stable R) (h : Link R x y) (s : Sol x.raw)
    (l : Pop x r t) (k : Pop y q u) : Alike x.raw y.raw t.raw u.raw := by
  induction l generalizing y q u with
  | beta =>
    cases h with
    | erase d => exact (d s).elim
    | app _ a b =>
      cases a with
      | erase d => exact (d s.left).elim
      | abs _ a =>
        cases k with
        | more m => cases m
        | beta =>
          rw [rawFire,rawFire]
          intro f g h
          exact (h (.beta (pairRefl a.raw) (pairRefl b.raw))).sync.mpr
  | @more ff rr gg pp aa qq bb l _ i j =>
    cases h with
    | erase d => exact (d s).elim
    | @app p q f g a b e h w =>
      obtain ⟨_,_,r,_,m⟩ := Link.pop stable h s.left l
      cases k with
      | beta => cases r
      | more k z =>
        obtain ⟨rfl,rfl⟩ := k.unique r
        intro F G d h'
        apply i h s.left k (fun t => F (.ap t aa.raw)) (fun t => G (.ap t b.raw))
          (fun _ _ _ _ h => d (.app h (pairRefl w.raw)))
        exact j (.app e m w) (s.fwd l.red.apL) z F G d h'

theorem Prefix.undoWith {R} (stable : Stable R) (h : Link R x y) (a : Sol x.raw) (l : Prefix m k x t)
    (r : Prefix m k y u) (e : Sync t.raw u.raw) : Sync x.raw y.raw := by
  induction l generalizing y with
  | nil => cases r; exact e
  | next p _ _ ih =>
    obtain ⟨_,_,g,_,k⟩ := Link.pop stable h a p
    cases r with | next i _ j =>
    obtain ⟨rfl,rfl⟩ := g.unique i
    exact popAlike stable h a p g id id (fun _ _ _ _ l => l) (ih k (a.fwd p.red) j e)

theorem Prefix.undo (h : Link Eq x y) (a : Sol x.raw) (l : Prefix m k x t)
    (r : Prefix m k y u) (e : Sync t.raw u.raw) : Sync x.raw y.raw :=
  undoWith stableEq h a l r e

def Return (n d : Nat) (x y : L) := Link Eq x y ∧
  ∃ a b, Flow n x a ∧ Flow n y b ∧ Link (Skew d) b a

/-- Track either simultaneous agreement or equality throughout descent. -/
def Fits (stage : Bool) (x y : Tm) := if stage then Sync x y else H x y

variable {stage : Bool}

private theorem Fits.ofSync (h : Sync v w) : Fits stage v w := by
  cases stage
  · exact h.eqH
  exact h

private theorem Fits.abs (h : Fits stage v w) (l : Approx v w) :
    Fits stage (.lam v) (.lam w) := by
  cases stage
  · exact H.abs h
  exact Sync.abs h l

private theorem Fits.app {a b} (h : Fits stage v w) (l : Approx v w)
    (e : Fits stage a b) (k : Approx a b) : Fits stage (.ap v a) (.ap w b) := by
  cases stage
  · exact H.app h e
  exact Sync.app h l e k

private theorem Fits.undo (h : Link Eq x y) (a : Sol x.raw) (l : Prefix m k x t)
    (r : Prefix m k y u) (e : Fits stage t.raw u.raw) : Fits stage x.raw y.raw := by
  cases stage
  · exact l.red.eqH.trans (H.trans e r.red.eqH.symm)
  exact Prefix.undo h a l r e

def Defect (stage : Bool) (n d : Nat) (x y : L) := Return n d x y ∧ ¬ Fits stage x.raw y.raw

theorem Return.reverse (h : Return n d x y) : Below y.raw x.raw := by
  obtain ⟨_,_,_,p,q,i⟩ := h
  exact Directed.below ⟨_,_,q.raw,p.raw,i.raw⟩

theorem Defect.live (h : Defect stage n d x y) : Sol x.raw := by
  refine Classical.byContradiction (fun u => h.2 (Fits.ofSync ⟨0,.erase u ?_⟩))
  intro _ g
  obtain ⟨_,_,_,p,q,i⟩ := h.1
  exact u ((i.raw.sol (g.fwd q.raw)).back p.raw)

private theorem splitDescend (l : Link Eq x y) (s : Sol x.raw)
    (i : Split n x a) (j : Split n y b) (r : Link (Skew d) b a)
    (h : ¬ Fits stage x.raw y.raw) (m : Nat) (u : Inside v x.raw) (p : Inside w y.raw) :
    ∃ g f, Move m g x ∧ Inside v g.raw ∧ Inside w f.raw ∧ Defect stage n d g f := by
  have t := (l.raw.sol s).fwd j.1.raw
  cases l with
  | erase e => exact (e s).elim
  | var => exact (h (Fits.ofSync (.refl _))).elim
  | abs _ k =>
    obtain ⟨_,rfl,z⟩ := i.1.abs
    obtain ⟨_,rfl,c⟩ := j.1.abs
    cases r with
    | erase e => exact (e t).elim
    | abs _ e =>
      exact ⟨_,_,.under _ _ _,u.under,p.under,⟨k,_,_,z,c,e⟩,fun d => h (d.abs k.raw)⟩
  | @app _ _ f₁ f₂ _ _ _ l k =>
    obtain ⟨_,_,rfl,g,a⟩ := i.2 rfl
    obtain ⟨_,_,rfl,f,b⟩ := j.2 rfl
    cases r with
    | erase e => exact (e t).elim
    | app _ i j =>
      by_cases z : Fits stage f₁.raw f₂.raw
      · exact ⟨_,_,.right _ _ _,u.right,p.right,⟨k,_,_,a,b,j⟩,fun e => h (z.app l.raw e k.raw)⟩
      exact ⟨_,_,.left _ _ _,u.left,p.left,⟨l,_,_,g,f,i⟩,z⟩

private theorem splitCuts (l : Link Eq x y) (s : Sol x.raw) (e : Run x rs)
    (i : Flow n x a) (j : Flow n y b) (r : Link (Skew d) b a)
    (bound : 2 * (n + rs.length * d) + 1 ≤ m) :
    ∃ x' y' a' b' k z, Prefix m k x x' ∧ Prefix m k y y' ∧ Prefix m z a a' ∧
      Prefix m z b b' ∧ Split n x' a' ∧ Split n y' b' ∧
      Link Eq x' y' ∧ Link (Skew d) b' a' := by
  have t := (l.raw.sol s).fwd j.raw
  have e' := l.equalRun s e
  obtain ⟨qs,g⟩ := runExists t
  obtain ⟨ps,f,w⟩ := Link.run (skewStable d) r t g
  obtain ⟨cut,same,small,high⟩ := aligned (j.thin e' g) (i.thin e f) w
  have cap (p) (h : cut p = false) := Nat.lt_of_lt_of_le (high _ h) bound
  obtain ⟨x',a',xa,aa,sa⟩ := i.cut e f small cap
  obtain ⟨y',b',yb,bb,sb⟩ := j.cut e' g small cap
  rw [sameBefore same] at bb
  have upper := Prefix.link (skewStable d) r t bb aa
  have lower := Prefix.link stableEq l s xa yb
  exact ⟨_,_,_,_,_,_,xa,yb,aa,bb,sa,sb,lower,upper⟩

theorem Defect.descend (h : Defect stage n d x y) (e : Run x rs)
    (bound : 2 * (n + rs.length * d) + 1 ≤ m) (u : Inside v x.raw) (p : Inside w y.raw) :
    ∃ g f, Relation.TransGen (Move m) g x ∧ Inside v g.raw ∧ Inside w f.raw ∧
      Defect stage n d g f := by
  have s := h.live
  obtain ⟨⟨l,a,b,i,j,r⟩,k⟩ := h
  obtain ⟨x',y',_,_,_,_,xa,yb,_,_,sa,sb,lower,upper⟩ := splitCuts l s e i j r bound
  have ne : ¬ Fits stage x'.raw y'.raw := fun e => k (Fits.undo l s xa yb e)
  obtain ⟨_,_,z,d,w,e⟩ := splitDescend lower (s.fwd xa.red) sa sb upper ne m
    (xa.inside u) (yb.inside p)
  refine ⟨_,_,?_,d,w,e⟩
  rcases xa.path with rfl|a
  · exact .single z
  exact (Relation.TransGen.single z).trans a

theorem compatible (h : Return n 0 x y) : Sync x.raw y.raw := by
  refine Classical.byContradiction (fun e => ?_)
  have a : Defect true n 0 x y := ⟨h,e⟩
  clear h e
  have w := Acc.transGen (safeAll (2*n+1) x)
  induction w generalizing y with
  | intro t _ ih =>
    obtain ⟨_,r⟩ := runExists a.live
    obtain ⟨_,_,p,_,_,g⟩ := a.descend r (m := 2*n+1) (by simp) (.refl _) (.refl _)
    exact ih _ p g

private theorem Flow.atVar {k} (h : Flow n (.v p k) a) : a = .v p k := by
  generalize e : L.v p k = t at h
  induction h with
  | refl => rfl
  | step l _ i => cases e; cases l; exact i rfl

private theorem atSplit (l : Link Eq x y) (s : Sol x.raw) (i : Split n x a) (j : Split n y b)
    (r : Link (Skew 0) b a)
    (ih : ∀ ⦃f g u v⦄, Move m f x → Link Eq f g → Flow n f u → Flow n g v →
      Link (Skew 0) v u → Sync v.raw u.raw) : Sync b.raw a.raw := by
  have t := (l.raw.sol s).fwd j.1.raw
  cases l with
  | erase h => exact (h s).elim
  | var =>
    rw [i.1.atVar, j.1.atVar]
    exact .refl _
  | abs _ h =>
    obtain ⟨_,rfl,z⟩ := i.1.abs
    obtain ⟨_,rfl,c⟩ := j.1.abs
    cases r with
    | erase e => exact (e t).elim
    | abs _ e => exact (ih (.under _ _ _) h z c e).abs e.raw
  | app _ h k =>
    obtain ⟨_,_,rfl,f,a⟩ := i.2 rfl
    obtain ⟨_,_,rfl,g,b⟩ := j.2 rfl
    cases r with
    | erase e => exact (e t).elim
    | app _ w z =>
      exact (ih (.left _ _ _) h f g w).app w.raw (ih (.right _ _ _) k a b z) z.raw

/-- The same cut proves agreement at the *other* end of the diagram.
    This also applies when the reductions have a single common source. -/
theorem compatibleEnd (l : Link Eq x y) (i : Flow n x a) (j : Flow n y b)
    (r : Link (Skew 0) b a) : Sync b.raw a.raw := by
  have safe := Acc.transGen (safeAll (2*n+1) x)
  induction safe generalizing y a b with
  | intro x _ ih =>
    by_cases s : Sol x.raw
    · have t := (l.raw.sol s).fwd j.raw
      obtain ⟨rs,e⟩ := runExists s
      obtain ⟨_,_,_,_,_,_,xa,_,aa,bb,sa,sb,lower,upper⟩ :=
        splitCuts l s e i j r (m := 2*n+1) (by simp)
      apply Prefix.undoWith (skewStable _) r t bb aa
      apply atSplit (m := 2*n+1) lower (s.fwd xa.red) sa sb upper
      intro f g u v mv d h k w
      apply ih f _ d h k w
      rcases xa.path with rfl|p
      · exact .single mv
      exact (Relation.TransGen.single mv).trans p
    have u : ¬ Sol a.raw := fun h => s (h.back i.raw)
    exact ⟨0,.erase (fun h => u (r.raw.sol h)) (fun _ => u)⟩

theorem Defect.long (h : Defect stage n d x y) (k : Nat) :
    ∃ a b rs, Inside x.raw a.raw ∧ Inside y.raw b.raw ∧ Defect stage n d a b ∧
      Run a rs ∧ k < rs.length := by
  let m := 2 * (n + k*d) + 1
  have step (g f : L) (w : Acc (Relation.TransGen (Move m)) g)
      (a : Defect stage n d g f) (u : Inside x.raw g.raw) (p : Inside y.raw f.raw) :
      ∃ a b rs, Inside x.raw a.raw ∧ Inside y.raw b.raw ∧ Defect stage n d a b ∧
        Run a rs ∧ k < rs.length := by
    induction w generalizing f with
    | intro t _ ih =>
      obtain ⟨rs,r⟩ := runExists a.live
      by_cases l : k < rs.length
      · exact ⟨_,_,_,u,p,a,r,l⟩
      have b := Nat.mul_le_mul_right d (Nat.le_of_not_gt l)
      obtain ⟨_,_,q,i,j,e⟩ := a.descend r (m := m) (by unfold m; omega) u p
      exact ih _ q _ e i j
  exact step x y (Acc.transGen (safeAll m x)) h (.refl _) (.refl _)

theorem plainReturn {a b : Tm} (l : Approx a b) (r : Below b a) :
    ∃ n d, Return n d (mark a) (mark b) := by
  obtain ⟨_,_,p,q,h⟩ := r.directed
  obtain ⟨i,t,u,rfl⟩ := Flow.label p (mark b) (rawMark _)
  obtain ⟨j,z,v,rfl⟩ := Flow.label q (mark a) (rawMark _)
  obtain ⟨d,e⟩ := linkPlain h (u.plain (plainMark _)) (v.plain (plainMark _))
  exact ⟨max j i,d,linkMark l,_,_,v.mono (Nat.le_max_left ..),u.mono (Nat.le_max_right ..),e⟩

private theorem longTurns {x y : Tm} (l : Approx x y) (r : Below y x) (e : ¬ Fits stage x y)
    (k : Nat) :
    ∃ a b m v w, Inside x a ∧ Inside y b ∧ Approx a b ∧ Below b a ∧
      (¬ Fits stage a b) ∧ Sol a ∧ Sol b ∧ k < m ∧ Turns m a v ∧ Turns m b w := by
  obtain ⟨n,d,h⟩ := plainReturn l r
  have q : Defect stage n d (mark x) (mark y) := ⟨h,by simpa only [rawMark]⟩
  obtain ⟨a,b,rs,i,j,t,u,z⟩ := q.long k
  rw [rawMark] at i j
  obtain ⟨_,v⟩ := u.turns
  obtain ⟨_,w⟩ := (t.1.1.equalRun t.live u).turns
  exact ⟨_,_,_,_,_,i,j,t.1.1.raw,t.1.reverse,t.2,t.live,t.1.1.raw.sol t.live,z,v,w⟩

/-- Every failure to synchronize in a structural comparison with a
    return forces arbitrarily long runs of *outer* head events, on
    further structural pairs which also fail to synchronize. -/
theorem unboundedTurns {x y : Tm} (l : Approx x y) (r : Below y x) (e : ¬ Sync x y)
    (k : Nat) :
    ∃ a b m v w, Inside x a ∧ Inside y b ∧ Approx a b ∧ Below b a ∧
      (¬ Sync a b) ∧ Sol a ∧ Sol b ∧ k < m ∧ Turns m a v ∧ Turns m b w :=
  longTurns (stage := true) l r e k

/-- A genuine difference in ℋ can be retained all the way down. -/
theorem strictTurns {x y : Tm} (l : Approx x y) (r : Below y x) (e : ¬ H x y)
    (k : Nat) :
    ∃ a b m v w, Inside x a ∧ Inside y b ∧ Approx a b ∧ Below b a ∧
      (¬ H a b) ∧ Sol a ∧ Sol b ∧ k < m ∧ Turns m a v ∧ Turns m b w :=
  longTurns (stage := false) l r e k

/-- From any representative on one side of a strict pair we can
    first choose comparable reducts. These two reducts can be fixed
    before the requested number of root events is specified. -/
theorem strictWitness {x y : Tm} (l : Below x y) (r : Below y x) (e : ¬ H x y) :
    ∃ u v, Red x u ∧ Red y v ∧ Approx u v ∧ ∀ k : Nat,
      ∃ a b m t w, Inside u a ∧ Inside v b ∧ Approx a b ∧ Below b a ∧
        (¬ H a b) ∧ Sol a ∧ Sol b ∧ k < m ∧ Turns m a t ∧ Turns m b w := by
  obtain ⟨_,_,p,q,h⟩ := l.directed
  exact ⟨_,_,p,q,h,strictTurns h ((Below.congr q.eqH p.eqH).mp r)
    (fun d => e (p.eqH.trans (d.trans q.eqH.symm)))⟩

/-- In particular a bound at the lower term alone suffices.
    This makes no bound on total size or on reduction length. -/
theorem boundedTurns {x y : Tm} (l : Approx x y) (r : Below y x)
    (h : ∃ k, ∀ a m v, Inside x a → Sol a → Turns m a v → m ≤ k) :
    Sync x y := by
  obtain ⟨k,h⟩ := h
  apply Classical.byContradiction
  intro e
  obtain ⟨_,_,_,_,_,i,_,_,_,_,s,_,z,d,_⟩ := unboundedTurns l r e k
  exact Nat.not_le_of_gt z (h _ _ _ i s d)

end RangeH.Marks.Clock
