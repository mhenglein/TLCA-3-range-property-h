import extension.Restricted

/- Given a structural comparison and a common reduct, copy the
   upper reduction downwards. Its residuals give another such
   comparison, now with the common reduct at the top. -/
namespace RangeH.Marks.Clock
open Tm Frontier
namespace Rule

variable {g h : Rule} {t u x y z a b d f w : Tm}

/-- The restriction on the upper reduction survives pruning. -/
def Down (g : Rule) :=
  ∀ ⦃b d x y⦄, Approx b d → Approx x y → Sol (ap (lam b) x) → g.use d y → g.use b x

theorem anyDown : any.Down := by intro _ _ _ _ _ _ _ _; trivial

theorem Dev.copy (p : g.Dev y u) (k : g.Down) (l : Approx x y) :
    ∃ t, g.Dev x t ∧ Paired x y t u := by
  induction p generalizing x with
  | var => exact ⟨_,.refl _ _,pairRefl l⟩
  | abs p i =>
    cases l with
    | erase e => exact ⟨_,.refl _ _,.erase e (.refl _) (.lam p.par)⟩
    | abs l =>
      obtain ⟨_,h,w⟩ := i l
      exact ⟨_,.abs h,.abs w⟩
  | app p q i j =>
    cases l with
    | erase e => exact ⟨_,.refl _ _,.erase e (.refl _) (.ap p.par q.par)⟩
    | app a b =>
      obtain ⟨_,h,w⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      exact ⟨_,.app h s,.app w t⟩
  | beta e p q i j =>
    by_cases s : Sol x
    · cases l with
      | erase d => exact (d s).elim
      | app a b =>
        cases a with
        | erase d => exact (d s.left).elim
        | abs a =>
          obtain ⟨_,h,w⟩ := i a
          obtain ⟨_,d,t⟩ := j b
          exact ⟨_,.beta (k a b s e) h d,.beta w t⟩
    exact ⟨_,.refl _ _,.erase s (.refl _) (.beta p.par q.par)⟩

theorem Path.copy (p : g.Path y u) (k : g.Down) (l : Approx x y) :
    ∃ t, g.Path x t ∧ Approx t u ∧ (Sync t u → Sync x y) := by
  induction p generalizing x with
  | nil => exact ⟨_,.nil _,l,id⟩
  | next h _ i =>
    obtain ⟨_,q,r⟩ := h.copy k l
    obtain ⟨_,m,n,d⟩ := i r.shape.2
    exact ⟨_,.next q m,n,fun e => r.sync.mpr (d e)⟩

/-- Keep both restrictions explicit. One can be unrestricted. -/
def Span (g h : Rule) (x y z : Tm) :=
  Approx x y ∧ g.Path x z ∧ h.Path y z

def Fails (g h : Rule) (x y z : Tm) := Span g h x y z ∧ ¬ Sync x y

def Problem (g h : Rule) (y : Tm) := ∃ x z, Fails g h x y z

theorem Span.live (p : Span g h x y z) : Sol x ↔ Sol y :=
  ⟨p.1.sol,fun s => (s.fwd p.2.2.red).back p.2.1.red⟩

theorem Fails.live (p : Fails g h x y z) : Sol x :=
  Classical.byContradiction fun d => p.2 ⟨0,.erase d (fun _ e => d (p.1.live.mpr e))⟩

theorem Fails.slide (p : Fails g h x y z) (k : h.Down) : Problem g h z := by
  obtain ⟨⟨l,a,b⟩,i⟩ := p
  obtain ⟨_,r,t,u⟩ := b.copy k l
  obtain ⟨_,d,j⟩ := r.cross a
  exact ⟨_,_,⟨t,d,j⟩,fun w => i (u w)⟩

/-- Close a return at a common reduct. The upper path in the
    original comparison is copied, whether restricted or not. -/
theorem close (l : Approx x y) (p : g.Path x t) (q : h.Path y u)
    (r : Approx u t) (k : h.Down) (w : ¬ (Sync x y ∧ Sync u t)) :
    Problem g h t := by
  obtain ⟨_,a,b,d⟩ := q.copy k l
  obtain ⟨_,f,m⟩ := a.cross p
  refine ⟨_,_,⟨approxTrans b r,f,m⟩,fun e => ?_⟩
  have s := e.interval b r
  exact w ⟨d s,s.symm.trans e⟩

theorem Path.atLam (p : g.Path (lam x) (lam y)) : g.Path x y := by
  obtain ⟨_,e,k⟩ := p.under
  cases e
  exact k

theorem Path.plug (p : g.Path a b) (q : g.Path x y) :
    g.Path (inst a x) (inst b y) := by
  have left : g.Path (inst a x) (inst b x) := by
    induction p with
    | nil => exact .nil _
    | next h _ i => exact .next (h.plug (.refl _ _)) i
  apply left.trans
  clear left p
  induction q with
  | nil => exact .nil _
  | next h _ i => exact .next ((Dev.refl _ _).plug h) i

theorem Path.separate {m t u} (p : g.Path (ap f x) z)
    (s : Sol (ap f x)) (a : Complete m (ap f x) t) (b : Complete m z u) :
    ∃ y w, z = ap y w ∧ g.Path f y ∧ g.Path x w := by
  rcases p.split with h|⟨d,y,lf,rx,_,r⟩
  · exact h
  have h := lf.red.ap rx.red
  have k := s.fwd h
  obtain ⟨_,_,e⟩ := completeExists k
  have sb := k.fwd (Red.beta d y)
  obtain ⟨_,_,w⟩ := completeExists sb
  have le := (a.project s h e).2.1
  have ge := (w.project sb r.red b).2.1
  have eq := (e.unique ⟨.next (.beta d y) w.1,w.2⟩).1
  omega

end Rule

end RangeH.Marks.Clock
