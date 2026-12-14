import extension.Obstruction

/- How large must a single unfinished subterm become?
   Discard every exposed binder and variable-headed spine, taking
   the maximum, not the sum, over the remaining components. -/
namespace RangeH.Marks
open Tm Frontier Guard

open Classical in
noncomputable def pendingSize : Tm → Nat
  | v _ => 0
  | lam u => pendingSize u
  | ap f x => if Neutral f then max (pendingSize f) (pendingSize x) else liveSize (ap f x)

variable {a b x y : Tm} {n : Nat}

private theorem neutralRed (h : Neutral a) (r : Red a b) : Neutral b := by
  induction r with
  | refl => exact h
  | step p _ ih => exact ih (h.par p)

theorem splitNeutral (n : Neutral a) (r : Red (ap a x) b) :
    ∃ f t, b = ap f t ∧ Red a f ∧ Red x t := by
  rcases splitApp r with h | ⟨_,q,_⟩
  · exact h
  cases neutralRed n q

private theorem neutralBelow (p : Neutral a) (q : Neutral b)
    (h : Below (ap a x) (ap b y)) : Below a b ∧ Below x y := by
  obtain ⟨_,_,r,t,e⟩ := h.directed
  obtain ⟨_,_,rfl,u,v⟩ := splitNeutral p r
  obtain ⟨_,_,rfl,w,z⟩ := splitNeutral q t
  cases e with
  | erase s _ => exact (s (Sol.fwd ((Neutral.app p).eval []) r)).elim
  | app i j => exact ⟨Directed.below ⟨_,_,u,w,i⟩,Directed.below ⟨_,_,v,z,j⟩⟩

private theorem neutralH (p : Neutral a) (q : Neutral b)
    (h : H (ap a x) (ap b y)) : H a b ∧ H x y := by
  obtain ⟨_,_,r,t,e⟩ := h.join
  obtain ⟨_,_,rfl,u,v⟩ := splitNeutral p r
  obtain ⟨_,_,rfl,w,z⟩ := splitNeutral q t
  cases e with
  | erase s _ => exact (s (Sol.fwd ((Neutral.app p).eval []) r)).elim
  | app i j => exact ⟨Join.eqH ⟨_,_,u,w,i⟩,Join.eqH ⟨_,_,v,z,j⟩⟩

private theorem bodyBelow (h : Below (lam a) (lam b)) : Below a b := by
  obtain ⟨_,_,r,t,e⟩ := h.directed
  obtain ⟨_,rfl,u⟩ := splitLam r
  obtain ⟨_,rfl,v⟩ := splitLam t
  refine Directed.below ⟨_,_,u,v,?_⟩
  cases e with
  | abs k => exact k
  | erase s _ => exact .erase (fun h => s (.under h)) (by simp)

private theorem neutralLeft (e : Approx a b) (s : Sol a) (p : Neutral b) : Neutral a := by
  induction e with
  | var i => exact .var i
  | abs => cases p
  | erase u _ => exact (u s).elim
  | app _ _ ih _ => cases p with | app q => exact .app (ih s.left q)

/-- Starting from x ⊑ y, extend downwards, alternating between the
    H-classes of the last two entries. The two H-classes may coincide. -/
private def Alternates : Nat → Tm → Tm → Prop
  | 0, _, _ => True
  | n+1, x, y => ∃ z, Approx z x ∧ H z y ∧ Alternates n z x

private theorem Alternates.abs (s : Sol (lam a)) (t : Sol (lam b))
    (k : Alternates n (lam a) (lam b)) : Alternates n a b := by
  induction n generalizing a b with
  | zero => trivial
  | succ n ih =>
    obtain ⟨z,e,h,l⟩ := k
    have u := h.symm.sol t
    cases e with
    | erase v _ => exact (v u).elim
    | abs e => exact ⟨_,e,unabsH h,ih u s l⟩

private theorem Alternates.app (p : Neutral a) (q : Neutral b)
    (k : Alternates n (ap a x) (ap b y)) : Alternates n a b ∧ Alternates n x y := by
  induction n generalizing a b x y with
  | zero => exact ⟨trivial,trivial⟩
  | succ n ih =>
    obtain ⟨z,e,h,l⟩ := k
    have u := h.symm.sol ((Neutral.app q).eval [])
    cases e with
    | erase v _ => exact (v u).elim
    | app f g =>
      have r := neutralLeft f u.left p
      obtain ⟨j,m⟩ := neutralH r q h
      obtain ⟨w,d⟩ := ih r p l
      exact ⟨⟨_,f,j,w⟩,⟨_,g,m,d⟩⟩

private theorem Alternates.live (k : Alternates n x y) (e : Approx x y) (d : ¬ H x y) :
    n+1 ≤ liveSize y := by
  have lt {x y} (r : Approx x y) (ne : ¬ H x y) : liveSize x < liveSize y := by
    rcases liveCompare r with s|⟨_,t⟩
    · exact s
    exact (ne t.eqH).elim
  induction n generalizing x y with
  | zero => have := lt e d; omega
  | succ n ih =>
    obtain ⟨z,f,h,l⟩ := k
    have a := ih l f (fun u => d (u.symm.trans h))
    exact Nat.lt_of_le_of_lt a (lt e d)

private theorem solOfDistinct (r : Below y x) (d : ¬ H x y) : Sol x :=
  Classical.byContradiction fun u =>
    d ((H.toBot u).trans (H.toBot (fun t => u (belowSol r t))).symm)

private theorem Alternates.pending (k : Alternates n x y) (e : Approx x y) (r : Below y x)
    (d : ¬ H x y) : n+1 ≤ pendingSize y := by
  have s := solOfDistinct r d
  induction y generalizing x with
  | v i => cases e with
    | erase u _ => exact (u s).elim
    | var => exact (d (.refl _)).elim
  | lam t ih =>
    cases e with
    | erase u _ => exact (u s).elim
    | abs f =>
      have u := (Shape.abs f).sol s
      exact ih (k.abs s u) f (bodyBelow r) (fun h => d (.abs h)) (by cases s; assumption)
  | ap f t ih ij =>
    rw [pendingSize]
    split
    next p =>
      cases e with
      | erase u _ => exact (u s).elim
      | @app g _ z _ k₁ k₂ =>
        have q := neutralLeft k₁ s.left p
        obtain ⟨l,m⟩ := neutralBelow p q r
        obtain ⟨u,v⟩ := k.app q p
        by_cases h : H g f
        · have ne : ¬ H z t := fun a => d (.app h a)
          exact Nat.le_trans (ij v k₂ m ne (solOfDistinct m ne)) (Nat.le_max_right _ _)
        exact Nat.le_trans (ih u k₁ l h s.left) (Nat.le_max_left _ _)
    exact k.live e d

/-- Prepend one step. A subsequent reduction of the top can always be
    copied to the previous top, where the induction hypothesis applies. -/
private theorem extendDown (l : Below a b) (r : Below b a) (n : Nat) :
    ∃ t, Red b t ∧ ∀ v, Red t v → ∃ u, Red a u ∧ Approx u v ∧ Alternates n u v := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨_,_,s,t,e⟩ := l.directed
    refine ⟨_,t,fun _ q => ?_⟩
    obtain ⟨_,p,h⟩ := followRight e q
    exact ⟨_,s.trans p,h,trivial⟩
  | succ n ih =>
    obtain ⟨_,s,k⟩ := ih r l
    obtain ⟨_,_,p,t,e⟩ := (Below.trans (.eq s.eqH.symm) l).directed
    refine ⟨_,t,fun _ q => ?_⟩
    obtain ⟨_,g,h⟩ := followRight e q
    obtain ⟨_,w,f,j⟩ := k _ (p.trans g)
    exact ⟨_,s.trans (p.trans g),h,_,f,w.eqH.symm.trans (t.trans q).eqH,j⟩

/-- A single component below the exposed head structure must grow.
    The growing total size or number of components would not suffice. -/
theorem pendingUnbounded (l : Below a b) (r : Below b a) (ne : ¬ H a b)
    (n) {u} (p : Red a u) : ∃ x, Red u x ∧ ∀ y, Red x y → n < pendingSize y := by
  obtain ⟨x,s,k⟩ := extendDown (r.trans (.eq p.eqH)) ((Below.eq p.eqH.symm).trans l) n
  refine ⟨x,s,fun y q => ?_⟩
  obtain ⟨v,t,e,h⟩ := k y q
  have eq := (p.trans (s.trans q)).eqH
  exact h.pending e ((Below.congr eq t.eqH).mp l) (fun d => ne (eq.trans (d.symm.trans t.eqH.symm)))

theorem pendingCriterion (l : Below a b) (r : Below b a) {u} (p : Red a u)
    (k : Nat) (small : ∀ x, Red u x → ∃ y, Red x y ∧ pendingSize y ≤ k) : H a b := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨x,q,h⟩ := pendingUnbounded l r ne k p
  obtain ⟨y,s,e⟩ := small x q
  exact Nat.not_lt_of_ge e (h y s)

end RangeH.Marks
