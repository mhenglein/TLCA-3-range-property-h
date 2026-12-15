import extension.TwoEventConvex

/- Form the second row of the commuting square on histories. The two
   maps into the centre give literally the same operator histories. -/
namespace RangeH.Marks.Clock.TwoEvent.History
open Frontier

variable {x y z a b u t : L} {P Q : List Word} {R : Word → Word → Prop}

theorem Batch.square (p : Batch P x y) (q : Batch Q x z) :
    ∃ t, Batch Q y t ∧ Batch P z t := by
  induction p generalizing z with
  | var => cases q; exact ⟨_,.var ..,.var ..⟩
  | abs _ i =>
    cases q with | abs l =>
    obtain ⟨_,e,f⟩ := i l
    exact ⟨_,.abs e,.abs f⟩
  | app c d i j =>
    cases q with
    | app m n =>
      obtain ⟨_,e,f⟩ := i m
      obtain ⟨_,l,k⟩ := j n
      exact ⟨_,.app e l,.app f k⟩
    | beta s m n =>
      cases c with | abs c =>
      obtain ⟨_,e,f⟩ := i (.abs m)
      obtain ⟨_,l,k⟩ := j n
      cases e with | abs e =>
      cases f with | abs f =>
      exact ⟨_,.beta s e l,f.fired k _ _⟩
  | beta s _ _ i j =>
    cases q with
    | app m n =>
      cases m with | abs m =>
      obtain ⟨_,e,f⟩ := i m
      obtain ⟨_,l,k⟩ := j n
      exact ⟨_,e.fired l _ _,.beta s f k⟩
    | beta _ m n =>
      obtain ⟨_,e,f⟩ := i m
      obtain ⟨_,l,k⟩ := j n
      exact ⟨_,e.fired l _ _,f.fired k _ _⟩

private theorem stripSquare (p : Trip P x y) (q : Batch Q x z) :
    ∃ t, Batch Q y t ∧ Trip P z t := by
  induction p generalizing z with
  | refl => exact ⟨_,q,.refl _⟩
  | step l _ i =>
    obtain ⟨_,e,f⟩ := l.square q
    obtain ⟨_,k,w⟩ := i e
    exact ⟨_,k,.step f w⟩

theorem Trip.square (p : Trip P x y) (q : Trip Q x z) :
    ∃ t, Trip Q y t ∧ Trip P z t := by
  induction q generalizing y with
  | refl => exact ⟨_,.refl _,p⟩
  | step l _ i =>
    obtain ⟨_,e,f⟩ := stripSquare p l
    obtain ⟨_,k,w⟩ := i f
    exact ⟨_,.step e k,w⟩

private theorem skip (p : Batch P y z) (s : ¬ Sol x.raw) :
    ∃ Q t, Batch Q x t ∧ Paired x.raw y.raw t.raw z.raw ∧ Match R t z :=
  ⟨[],_,.refl _ _,.erase s (.refl _) p.raw,.erase s⟩

theorem Batch.follow (w : ClosedUnder R) (p : Batch P y z) (r : Match R x y) :
    ∃ Q t, Batch Q x t ∧ Paired x.raw y.raw t.raw z.raw ∧ Match R t z := by
  induction p generalizing x with
  | var =>
    cases r with
    | erase s => exact skip (P := P) (.var ..) s
    | var _ e => exact ⟨[],_,.var ..,.var _,.var _ e⟩
  | abs k i =>
    cases r with
    | erase s => exact skip (.abs k) s
    | abs e h =>
      obtain ⟨_,_,a,b,c⟩ := i h
      exact ⟨_,_,.abs a,.abs b,.abs e c⟩
  | app k l i j =>
    cases r with
    | erase s => exact skip (.app k l) s
    | app e h t =>
      obtain ⟨A,_,a,b,c⟩ := i h
      obtain ⟨B,_,u,v,z⟩ := j t
      exact ⟨A++B,_,.app (a.mono (List.subset_append_left ..))
        (u.mono (List.subset_append_right ..)),.app b v,.app e c z⟩
  | beta g k l i j =>
    cases r with
    | erase s => exact skip (.beta g k l) s
    | app e h t =>
      cases h with
      | erase s => exact skip (.beta g k l) (fun a => s a.left)
      | @abs r _ _ _ o d =>
        obtain ⟨A,_,a,b,c⟩ := i d
        obtain ⟨B,_,u,v,z⟩ := j t
        refine ⟨r.log :: (A++B),_,.beta (List.mem_cons_self ..)
          (a.mono (by intro _ m; simp [m])) (u.mono (by intro _ m; simp [m])),?_,
          Match.fired w e o c z⟩
        rw [rawFire,rawFire]
        exact .beta b v

def BetweenTerms (a b c d : Tm) := ∀ m, Approx a m → Approx m b →
  ∃ n, Red m n ∧ Approx c n ∧ Approx n d

private theorem carry {s t u v} (p : Paired s t u v) : BetweenTerms s t u v := by
  have dead {s t u v} (q : Paired s t u v) (e : ¬ Sol s) : BetweenTerms s t u v := by
    intro m _ b
    obtain ⟨_,r,w⟩ := followRight b q.par.2.red
    exact ⟨_,r,.erase (fun h => e (h.back q.par.1.red)) (by simp),w⟩
  induction p with
  | erase e l r => exact dead (.erase e l r) e
  | var =>
    intro _ e h
    exact ⟨_,.refl _,e,h⟩
  | @abs a b c d p i =>
    by_cases s : Sol (Tm.lam a)
    · intro _ e h
      cases e with
      | erase d => exact (d s).elim
      | abs e =>
        cases h with
        | erase d => exact (d ((Shape.abs e).sol s)).elim
        | abs h =>
          obtain ⟨_,r,k,l⟩ := i _ e h
          exact ⟨_,r.lam,.abs k,.abs l⟩
    exact dead (.abs p) s
  | @app a b c d w x y z p q i j =>
    by_cases s : Sol (Tm.ap a w)
    · intro _ e h
      cases e with
      | erase v => exact (v s).elim
      | app e f =>
        cases h with
        | erase v => exact (v ((Shape.app e f).sol s)).elim
        | app h g =>
          obtain ⟨_,r,k,l⟩ := i _ e h
          obtain ⟨_,o,t,m⟩ := j _ f g
          exact ⟨_,r.ap o,.app k t,.app l m⟩
    exact dead (.app p q) s
  | @beta a b c d w x y z p q i j =>
    by_cases s : Sol (Tm.ap (Tm.lam a) w)
    · intro _ e h
      cases e with
      | erase v => exact (v s).elim
      | app e f =>
        cases h with
        | erase v => exact (v ((Shape.app e f).sol s)).elim
        | app h g =>
          cases e with
          | erase v => exact (v s.left).elim
          | abs e =>
            cases h with
            | erase v => exact (v ((Shape.abs e).sol s.left)).elim
            | abs h =>
              obtain ⟨_,r,k,l⟩ := i _ e h
              obtain ⟨_,o,t,m⟩ := j _ f g
              exact ⟨_,(r.lam.ap o).trans (.beta _ _),k.plug t,l.plug m⟩
    exact dead (.beta p q) s

theorem Trip.follow (w : ClosedUnder R) (p : Trip P y z) (r : Match R x y) :
    ∃ Q t, Trip Q x t ∧ Match R t z ∧ (Sync t.raw z.raw → Sync x.raw y.raw) ∧
      (Twin x.raw y.raw → Twin t.raw z.raw) ∧ BetweenTerms x.raw y.raw t.raw z.raw := by
  induction p generalizing x with
  | refl => exact ⟨[],_,.refl _,r,id,id,fun _ l s => ⟨_,.refl _,l,s⟩⟩
  | step l _ i =>
    obtain ⟨A,_,p,a,b⟩ := l.follow w r
    obtain ⟨B,_,q,c,d,e,f⟩ := i b
    refine ⟨A++B,_,.step (p.mono (List.subset_append_left ..))
      (q.mono (List.subset_append_right ..)),c,fun t => a.sync.mpr (d t),fun t => e (a.twin t),?_⟩
    intro m g h
    obtain ⟨_,v,j,k⟩ := carry a _ g h
    obtain ⟨_,t,y,z⟩ := f _ j k
    exact ⟨_,v.trans t,y,z⟩


namespace Grid
variable {f g : Nat → Word} {k : Nat → Nat}

def Reads (f g : Nat → Word) (p q : Word) := p.flatMap f = q.flatMap g

def Plain (f : Nat → Word) := ∀ i, i < 4 → f i = [i]

theorem closed (s : Plain f) : ClosedUnder (fun p q => p.flatMap f = q) := by
  refine ⟨rfl,?_,?_⟩
  · intro a b x y h k
    rw [List.flatMap_append,h,k]
  intro p q h c
  cases c <;> simp [tick,h,s 0 (by decide),s 1 (by decide),s 2 (by decide),s 3 (by decide)]

/-- The first four symbols still describe new contractions.
    The other symbols encode two disjoint copies of the old alphabet. -/
def lo (n : Nat) := 2*n + 4
def hi (n : Nat) := 2*n + 5

def side (b : Bool) (i : Nat) : Word :=
  if i < 4 then [i] else if i%2 = (if b then 1 else 0) then [(i-4)/2] else []

theorem plain (b) : Plain (side b) := by intro i h; simp [side,h]

def fee (k : Nat → Nat) (b : Bool) (i : Nat) := cost k (side b i)

theorem common (k) : SameTicks (fee k false) (fee k true) := by
  simp [SameTicks,fee,side]

theorem total (k b p) : cost (fee k b) p = cost k (p.flatMap (side b)) := by
  induction p with
  | nil => rfl
  | cons i p ih => simp [cost,fee] at *; omega

private def tag (p q : Label) := base (p.log.map lo ++ q.log.map hi)

private theorem prices (p q) :
    (tag p q).log.flatMap (side false) = p.log ∧ (tag p q).log.flatMap (side true) = q.log := by
  have l (i) : side false (lo i) = [i] ∧ side true (lo i) = [] := by
    simp [side,lo,Nat.add_mod]; omega
  have r (i) : side false (hi i) = [] ∧ side true (hi i) = [i] := by
    simp [side,hi,Nat.add_mod, show ¬ 2*i+5 < 4 by omega]; omega
  have left (w : Word) : (w.map lo).flatMap (side false) = w ∧ (w.map lo).flatMap (side true) = [] := by
    induction w with
    | nil => exact ⟨rfl,rfl⟩
    | cons i _ ih => simp [l i,ih]
  have right (w : Word) : (w.map hi).flatMap (side false) = [] ∧ (w.map hi).flatMap (side true) = w := by
    induction w with
    | nil => exact ⟨rfl,rfl⟩
    | cons i _ ih => simp [r i,ih]
  simp [tag,base,left _,right _]

def Copies (b : Bool) (p q : Word) := p.flatMap (side b) = q

theorem record (l : Approx x.raw y.raw) :
    ∃ t, t.raw = x.raw ∧ Match (Copies false) t x ∧ Match (Copies true) t y := by
  generalize e : x.raw = a at l
  generalize j : y.raw = b at l
  induction l generalizing x y with
  | erase h =>
    subst_vars
    exact ⟨_,rfl,.erase h,.erase h⟩
  | var =>
    cases x <;> cases e <;> cases y <;> cases j
    exact ⟨.v (tag _ _) _,rfl,.var _ (prices ..).1,.var _ (prices ..).2⟩
  | abs _ i =>
    cases x <;> cases e <;> cases y <;> cases j
    obtain ⟨_,eq,r,s⟩ := i rfl rfl
    exact ⟨.lam (tag _ _) _,congrArg Tm.lam eq,.abs (prices ..).1 r,.abs (prices ..).2 s⟩
  | app _ _ i n =>
    cases x <;> cases e <;> cases y <;> cases j
    obtain ⟨_,eq,r,s⟩ := i rfl rfl
    obtain ⟨_,eq',u,v⟩ := n rfl rfl
    exact ⟨.ap (tag _ _) _ _,congr (congrArg Tm.ap eq) eq',
      .app (prices ..).1 r u,.app (prices ..).2 s v⟩

private theorem overlap (l : Match (Copies true) x z) (r : Match (Copies false) y z)
    (e : Twin y.raw z.raw) : Match (Reads (side true) (side false)) x y := by
  induction l generalizing y with
  | erase h => exact .erase h
  | var _ u =>
    cases r with
    | erase h => exact (h (e.flip.sol (.var _ _))).elim
    | var _ v => exact .var _ (Eq.trans u (Eq.symm v))
  | abs u a i =>
    cases r with
    | erase h => exact .erase (fun s => h (e.flip.sol ((Shape.abs a.raw).sol s)))
    | abs v b =>
      cases e with
      | erase _ n => exact .erase (fun s => n rfl ((Shape.abs a.raw).sol s))
      | abs e => exact .abs (Eq.trans u (Eq.symm v)) (i b e)
  | app u a b i j =>
    cases r with
    | erase h => exact .erase (fun s => h (e.flip.sol ((Shape.app a.raw b.raw).sol s)))
    | app v c d =>
      cases e with
      | erase _ n => exact .erase (fun s => n rfl ((Shape.app a.raw b.raw).sol s))
      | app h e => exact .app (Eq.trans u (Eq.symm v)) (i c h) (j d e)

/-- The two paths out of the lower endpoint form a new fork.
    Its overlapping costs come from one and the same labelled join. -/
structure Row (x y z a b t : L) : Prop where
  source : t.raw = x.raw
  oldLeft : Match (Copies false) t x
  oldRight : Match (Copies true) t y
  paths : ∃ P Q, Trip P t a ∧ Trip Q t b
  left : Match (Copies true) b z
  right : Match (Copies false) a z
  middle : Twin a.raw z.raw
  between : BetweenTerms x.raw y.raw b.raw a.raw
  reflects : Sync b.raw z.raw → Sync x.raw y.raw

theorem row (l : Approx x.raw y.raw) (p : Trip P x z) (q : Trip Q y z) :
    ∃ a b t, Row x y z a b t := by
  obtain ⟨_,e,u,v⟩ := record l
  obtain ⟨_,_,i,r,_,j,_⟩ := p.follow (closed (plain false)) u
  obtain ⟨_,_,m,s,h,_,w⟩ := q.follow (closed (plain true)) v
  have eq := j (by rw [e]; exact .refl _ _)
  refine ⟨_,_,_,e,u,v,⟨_,_,i,m⟩,s,r,eq,?_,
    fun d => by rw [← e]; exact h d⟩
  rw [e] at w
  intro t p q
  obtain ⟨_,f,g,b⟩ := w t p q
  exact ⟨_,f,g,approxTrans b (forgetTwin eq.flip)⟩

theorem Row.matches (h : Row x y z a b t) :
    Match (Reads (side true) (side false)) b a := overlap h.left h.right h.middle

private theorem self (x : L) : Match Eq x x := by
  induction x with
  | v => exact .var _ rfl
  | lam _ _ i => exact .abs rfl i
  | ap _ _ _ i j => exact .app rfl i j

theorem Row.agree (h : Row x y z a b t) (s : 1 ≤ k 2)
    (r : Match (Blend (fee k false) (fee k true)) b a) : Sync x.raw y.raw := by
  obtain ⟨_,_,p,q⟩ := h.paths
  have e : 1 ≤ fee k false 2 := by simpa [fee,side,cost]
  have l := (convex (common k) e (self _) p q (self _) (.refl _) r).2
  exact h.reflects (l.trans ⟨0,h.middle⟩)

end Grid

end RangeH.Marks.Clock.TwoEvent.History
