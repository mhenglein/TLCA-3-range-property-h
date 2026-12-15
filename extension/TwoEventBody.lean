import extension.FixedOperator

/- The operator immediately before substitution in the two-event test
   may itself contain the parameter. The comparison rules out a neutral
   head in the open argument. -/
namespace RangeH.Marks.Clock.TwoEvent
open Tm Frontier FixedOperator

variable {a b t f q x y z l r : Tm}

def Input (q : Tm) := q = ident ∨ q = v 0

def feed (q : Tm) := lam (ap (v 0) (wk q))

theorem Input.plug (h : Input q) : inst q ident = ident := by
  rcases h with rfl | rfl <;> rfl

theorem feedStep (q t) : Red (ap (feed q) t) (ap t q) := by
  have d := Red.beta (ap (v 0) (wk q)) t
  change Red _ (ap t (inst (wk q) t)) at d
  rwa [inst_wk] at d

private theorem exposeTurn (h : Turn (ap a x) y) :
    ∃ n u, Turns n a (lam u) ∧ inst u x = y := by
  generalize e : ap a x = w at h
  induction h generalizing a with
  | beta => cases e; exact ⟨_,_,.nil _,rfl⟩
  | more p _ _ i =>
    cases e
    obtain ⟨_,_,j,d⟩ := i rfl
    exact ⟨_,_,.next p j,d⟩

private theorem preimage (p : inst f ident = D) :
    ∃ q, Input q ∧ f = feed q := by
  cases f with
  | v i => cases i <;> cases p
  | ap => cases p
  | lam g =>
    cases g with
    | v i => cases i with
      | zero => cases p
      | succ j => cases j <;> cases p
    | lam => cases p
    | ap k d =>
      have eq := Tm.ap.inj (Tm.lam.inj p)
      have head : k = v 0 := by
        have w := eq.1
        cases k with
        | v i => cases i with
          | zero => rfl
          | succ j => cases j <;> cases w
        | ap | lam => cases w
      subst k
      have w := eq.2
      cases d with
      | v i => cases i with
        | zero => cases w
        | succ j => cases j with
          | zero => exact ⟨v 0,.inr rfl,rfl⟩
          | succ => cases w
      | ap => cases w
      | lam e =>
        cases e with
        | v i => cases i with
          | zero => exact ⟨ident,.inl rfl,rfl⟩
          | succ j => cases j with
            | zero => cases w
            | succ l => cases l <;> cases w
        | ap | lam => cases w

/-- The second event exposes λu.(λx.x q) T, where q is I or u. -/
theorem origin (m : Turns 2 (ap D a) (ap D b)) :
    ∃ n q t, Input q ∧ Turns n a (lam (ap (feed q) t)) ∧ inst t ident = b := by
  cases m with | next p m =>
  have h : Turn (ap D a) (ap a ident) := .beta _ _
  cases p.unique h
  cases m with | next d m =>
  cases m
  obtain ⟨n,u,w,e⟩ := exposeTurn d
  cases u with
  | v i => cases i <;> cases e
  | lam => cases e
  | ap f t =>
    obtain ⟨q,i,rfl⟩ := preimage (Tm.ap.inj e).1
    exact ⟨_,_,_,i,w,(Tm.ap.inj e).2⟩

/-- If the open body returns an application whose children after
    substitution compare to the original pair, its operator must
    already admit reduction to a lambda before substitution. -/
theorem unblocked (s : Sol (ap a x)) (p : Red a (lam (ap t q)))
    (k : Parts (ap a x) (inst (ap t q) x) ∨ Parts (inst (ap t q) x) (ap a x)) :
    ∃ u, Red t (lam u) := by
  apply Classical.byContradiction
  intro h
  have block : Blocked t := fun u r => h ⟨u,r⟩
  obtain ⟨n,c,j⟩ := Calls.last s
  have d : Calls n (inst (ap t q) x) := by
    rcases k with k|k
    · exact (Calls.ordered k s).mp c
    exact (Calls.ordered k (s.fwd (p.apL.trans (.beta _ _)))).mpr c
  exact j (.more p block d)

theorem body (s : Sol (ap D a)) (m : Turns 2 (ap D a) (ap D b))
    (k : Below a b ∨ Below b a) :
    ∃ n q t u, Input q ∧ Turns n a (lam (ap (feed q) t)) ∧ inst t ident = b ∧
      Red t (lam u) := by
  obtain ⟨n,q,t,i,w,rfl⟩ := origin m
  have e : Red a (lam (ap t q)) := w.red.trans (feedStep q t).lam
  have live : Sol (ap a ident) := s.fwd (.beta _ _)
  have g : inst (ap t q) ident = ap (inst t ident) ident := by
    change ap _ (inst q ident) = _
    rw [i.plug]
  obtain ⟨u,d⟩ := unblocked live e (by
    rw [g]
    exact k.imp (fun l => Parts.apps.mpr ⟨l,.refl _⟩) (fun l => Parts.apps.mpr ⟨l,.refl _⟩))
  exact ⟨_,_,_,_,i,w,rfl,d⟩

/-- Keep the structural middle when choosing fresh reducts of both
    endpoints. The new middle is a reduct of the given one. -/
theorem refineInterval (p : Red a l) (h : Approx l z) (j : Approx z r) (d : Red b r)
    (u : Red a x) (v : Red b y) :
    ∃ l' z' r', Red x l' ∧ Red z z' ∧ Red y r' ∧ Approx l' z' ∧ Approx z' r' := by
  obtain ⟨_,g,k⟩ := p.join u
  obtain ⟨_,w,i⟩ := followLeft h g
  obtain ⟨_,e,m⟩ := followLeft j w
  obtain ⟨_,f,c⟩ := (d.trans e).join v
  obtain ⟨_,o,t⟩ := followRight m f
  obtain ⟨_,n,s⟩ := followRight i o
  exact ⟨_,_,_,k.trans n,w.trans o,c,s,t⟩

/-- Two slices of the same binary body W. The newer variable (0)
    receives I or the older variable (1) in the left slice. In the
    right slice only the older variable receives I. -/
def right (w : Tm) := sub (up (push ident v)) w

theorem diagonal {w} (i : Input q) : inst (inst w q) ident = inst (right w) ident := by
  rw [right,inst_up,inst,inst,sub_sub]
  congr 1
  funext k
  cases k with
  | zero => exact i.plug
  | succ => rfl

theorem slices (s : Sol (ap D a)) (m : Turns 2 (ap D a) (ap D b))
    (p : Red a l) (d : Red b r) (h : Approx l z) (j : Approx z r) :
    ∃ q w x y u, Input q ∧ Red a (lam (inst w q)) ∧ Red b (lam (right w)) ∧
      Red (inst w q) x ∧ Red z (lam u) ∧ Red (right w) y ∧ Approx x u ∧ Approx u y := by
  have k : Below a b := Directed.below ⟨_,_,p,d,approxTrans h j⟩
  obtain ⟨_,q,t,w,i,g,rfl,f⟩ := body s m (.inl k)
  have left : Red a (lam (inst w q)) := g.red.trans
    ((feedStep q t).trans (f.apL.trans (.beta _ _))).lam
  have other : Red (inst t ident) (lam (right w)) := f.mapSub (fun _ => .refl _)
  obtain ⟨_,_,_,e,o,n,m',l'⟩ := refineInterval p h j d left other
  obtain ⟨x,rfl,ex⟩ := Guard.splitLam e
  obtain ⟨y,rfl,ny⟩ := Guard.splitLam n
  have live := s.fwd ((left.trans e).apR)
  have live' : Sol (lam x) := (live.fwd (.beta _ _)).left
  cases m' with
  | erase dead _ => exact (dead live').elim
  | abs mx =>
    cases l' with
    | erase dead _ => exact (dead ((Shape.abs mx).sol live')).elim
    | abs ly => exact ⟨_,_,_,_,_,i,left,other,ex,o,ny,mx,ly⟩

end RangeH.Marks.Clock.TwoEvent
