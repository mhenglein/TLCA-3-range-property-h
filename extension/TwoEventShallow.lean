import extension.TwoEventWidth
import extension.TwoEventWeight

/- Apply the depth obstruction to each argument reduction. An
   outside substitution and internal reductions are both allowed. -/
namespace RangeH.Marks.Clock.TwoEvent.Track.Shallow
open Tm Frontier Words

variable {x y z t u f a b d : Tm}

def Far (b a : Tm) :=
  ∃ s d t p q, Red (sub (up s) b) d ∧ Red (sub s a) t ∧ Sol (ap (lam d) t) ∧
    Live d p ∧ Occurs d p 0 ∧ 2 ≤ depth p ∧ Live t q ∧ 1 ≤ depth q

private theorem inherited (k : ¬ Far b a) (p : Par b d) (q : Par a t) :
    ¬ Far d t := by
  rintro ⟨s,_,_,_,_,f,g,i,j,h⟩
  apply k
  exact ⟨s,_,_,_,_,(p.red.mapSub (fun _ => .refl _)).trans f,
    (q.red.mapSub (fun _ => .refl _)).trans g,i,j,h⟩

private theorem outside (k : ¬ Far b a) (r : Env) :
    ¬ Far (sub (up r) b) (sub r a) := by
  rintro ⟨s,_,_,_,_,f,g,i,j,h⟩
  have eq : (fun i => sub (up s) (up r i)) = up (fun i => sub s (r i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact sub_wk _ _
  rw [sub_sub,eq] at f
  rw [sub_sub] at g
  exact k ⟨_,_,_,_,_,f,g,i,j,h⟩

def shallow : Rule := ⟨fun b a => ¬ Far b a,inherited,outside⟩

theorem down : shallow.Down := by
  intro b d a t i j _ c
  rintro ⟨s,_,_,_,_,p,q,m,v,o,l,z,f⟩
  obtain ⟨_,r,g⟩ := followLeft (i.mapSub (s := up s) (r := up s) (fun _ => .refl _ _)) p
  obtain ⟨_,w,h⟩ := followLeft (j.mapSub (s := s) (r := s) (fun _ => .refl _ _)) q
  exact c ⟨_,_,_,_,_,r,w,(Shape.app (.abs g) h).sol m,v.mono g,o.mono v g,l,z.mono h,f⟩

theorem flat : Flat shallow := by
  intro b a k s p q l o v
  have j : up Tm.v = Tm.v := by funext i; cases i <;> rfl
  by_cases h : depth p ≤ 1
  · exact .inl h
  right
  apply Classical.byContradiction
  intro e
  apply k
  refine ⟨Tm.v,b,a,p,q,?_,?_,s,l,o,by omega,v,by omega⟩
  · rw [j,sub_id]; exact .refl _
  rw [sub_id]; exact .refl _

theorem restrictions (l : Approx x y) (p : Red x t) (q : Red y u)
    (r : Approx u t) (c : shallow.Path x t ∨ shallow.Path y u) :
    Sync x y ∧ Sync u t := by
  rcases c with f|g
  · exact Track.single l f (Rule.unrestricted q) r Rule.anyDown (.inl flat)
  exact Track.single l (Rule.unrestricted p) g r down (.inr flat)

variable {ps qs : List Contraction}

private theorem fixed (d : OneRedex.Normal t) (r : Red t u) : t = u := by
  induction r with
  | refl => rfl
  | step a _ i =>
    cases NormalTest.fixed d a
    exact i d

theorem supply (b) : shallow.use b ident := by
  rintro ⟨_,_,_,_,_,_,r,_,_,_,_,l,k⟩
  rw [ci.fixed] at r
  cases fixed (.abs (.var _)) r
  cases l with
  | under u => cases u; exact Nat.not_succ_le_zero 0 k

theorem feed (a) : shallow.use (ap (v 0) ident) a := by
  rintro ⟨_,_,_,_,_,r,_,_,l,_,k,_⟩
  rw [sub,ci.fixed] at r
  change Red (ap (v 0) ident) _ at r
  cases fixed (.app (.var _) (.var _) (.abs (.var _))) r
  cases l with
  | left _ l => cases l; exact Nat.not_succ_le_zero 1 k
  | right _ l =>
    cases l with
    | under u => cases u; exact Nat.not_succ_le_self 1 k

def spine : Nat → Tm
  | 0 => v 0
  | n+1 => ap (spine n) (v 0)

theorem copies (n a) : shallow.use (spine n) a := by
  rintro ⟨s,_,_,_,_,r,_,_,l,_,k,_⟩
  have g : sub (up s) (spine n) = spine n ∧ Neutral (spine n) ∧
      OneRedex.Normal (spine n) ∧ Bound 1 (spine n) := by
    clear r
    induction n with
    | zero => exact ⟨rfl,.var _,.var _,by intro _ w; cases w; decide⟩
    | succ n i =>
      rw [spine,sub,i.1]
      refine ⟨rfl,.app i.2.1,.app i.2.1 i.2.2.1 (.var _),?_⟩
      intro _ w
      cases w with
      | left _ q => simpa using i.2.2.2 _ q
      | right _ q => cases q; decide
  rw [g.1] at r
  cases fixed g.2.2.1 r
  exact Nat.not_succ_le_self 1 (Nat.le_trans k (g.2.2.2 _ l))

private theorem none {n p} (l : Live t p) (o : Occurs t p n) (h : Rule.Idle n t) : False := by
  induction o with
  | here =>
    cases h with
    | dead d => exact d l.sol
    | var i => exact i rfl
  | under _ j =>
    cases h with
    | dead d => exact d l.sol
    | abs h => cases l with | under l => exact j l h
  | left _ _ j =>
    cases h with
    | dead d => exact d l.sol
    | app h _ => cases l with | left _ l => exact j l h
  | right _ _ j =>
    cases h with
    | dead d => exact d l.sol
    | app _ h => cases l with | right _ l => exact j l h

theorem unused (a b) : shallow.use (wk b) a := by
  rintro ⟨_,_,_,_,_,r,_,_,l,o,_⟩
  rw [sub_wk] at r
  have idle {x y} (h : Red x y) (i : Rule.Idle 0 x) : Rule.Idle 0 y := by
    induction h with
    | refl => exact i
    | step p _ j => exact j (i.step p)
  exact none l o (idle r (.unused _))

open FixedOperator

theorem crossing (b) : shallow.Path (ap D (lam b)) (inst b ident) :=
  .next (.beta (feed _) (.refl _ _) (.refl _ _))
    (.next (.beta (supply _) (.refl _ _) (.refl _ _)) (.nil _))

/-- Every list of individual contractions includes a site with
    a nested insertion. -/
def Needs (x t : Tm) :=
  ∀ ps, Serial x ps t → ∃ c ∈ ps, Far c.body c.arg

theorem needs (h : ¬ shallow.Path x t) : Needs x t := by
  intro ps p
  apply Classical.byContradiction
  intro k
  exact h (p.within fun c e d => k ⟨c,e,d⟩)

private theorem endpoints {l r z : Tm} (p : Red x l) (q : Red x r)
    (i : Approx l z) (j : Approx z r) (bad : ¬ H x z) :
    (¬ shallow.Path x l) ∧ (¬ shallow.Path x r) := by
  have h (k : shallow.Path x r ∨ shallow.Path x l) : False := by
    have s := (restrictions (.refl _ _) q p (approxTrans i j) k).2
    exact bad (p.eqH.trans (s.interval i j).eqH)
  exact ⟨fun e => h (.inr e),fun e => h (.inl e)⟩

theorem exposed {b z l r : Tm} {forward : Bool}
    (m : if forward then inst d ident = ap D b else inst d ident = ap D a)
    (v : if forward then a = lam d else b = lam d)
    (p : Red a l) (q : Red b r) (i : Approx l z) (j : Approx z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    Needs a l ∧ Needs b r := by
  have f : Approx (ap D l) (ap D z) := .app (.refl _ _) i
  have g : Approx (ap D z) (ap D r) := .app (.refl _ _) j
  have k := crossing d
  cases forward with
  | true =>
    change a = lam d at v
    change inst d ident = ap D b at m
    rw [m,← v] at k
    obtain ⟨h,u⟩ := endpoints p.apR (k.red.trans q.apR) f g bad
    exact ⟨needs fun e => h ((Rule.Path.nil D).app e),
      needs fun e => u (k.trans ((Rule.Path.nil D).app e))⟩
  | false =>
    change b = lam d at v
    change inst d ident = ap D a at m
    rw [m,← v] at k
    obtain ⟨h,u⟩ := endpoints (k.red.trans p.apR) q.apR f g
      (fun e => bad (k.red.eqH.symm.trans e))
    exact ⟨needs fun e => h (k.trans ((Rule.Path.nil D).app e)),
      needs fun e => u ((Rule.Path.nil D).app e)⟩

theorem refineBoth {b z l r : Tm} {forward : Bool}
    (m : if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a))
    (p : Red a l) (q : Red b r) (i : Approx l z) (j : Approx z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    ∃ a' b' d l' z' r', Red a a' ∧ Red b b' ∧
      (if forward then a' = lam d ∧ inst d ident = ap D b'
        else b' = lam d ∧ inst d ident = ap D a') ∧
      Red a' l' ∧ Red z z' ∧ Red b' r' ∧ Approx l' z' ∧ Approx z' r' ∧
      (¬ H (ap D a') (ap D z')) ∧ (Growth.Needs a' l' ∧ Growth.Needs b' r') ∧
      Needs a' l' ∧ Needs b' r' := by
  obtain ⟨_,_,d,_,_,_,p,q,f,e,t,u,g,k,ne,o⟩ :=
    Growth.refineBoth (forward := forward) m p q i j bad
  refine ⟨_,_,_,_,_,_,p,q,f,e,t,u,g,k,ne,o,?_⟩
  apply exposed (d := d) (forward := forward) _ _ e u g k ne
  · cases forward <;> exact And.right f
  cases forward <;> exact And.left f

end RangeH.Marks.Clock.TwoEvent.Track.Shallow
