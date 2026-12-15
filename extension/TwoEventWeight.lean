import extension.TwoEventBody
import extension.TwoEventSpines
import extension.TwoEventWaiver

/- A single controlled arm suffices. The measure is the number
   of live variable leaves, with spine costs to break ties. -/
namespace RangeH.Marks.Clock.TwoEvent.Growth
open Frontier Tm Minimum

variable {g h : Rule} {x y z u t b d a f : Tm}

def Nonincreasing (g : Rule) :=
  ∀ ⦃b a⦄, g.use b a → Sol (ap (lam b) a) →
    mass 0 (inst b a) ≤ mass 0 (ap (lam b) a)

theorem Nonincreasing.dev (s : Nonincreasing g) (p : g.Dev x y) : mass 0 y ≤ mass 0 x := by
  have left {b d} (r : Par b d) (l : mass 0 d ≤ mass 0 b) :
      mass 0 (lam d) ≤ mass 0 (lam b) := by
    by_cases w : Sol (lam d)
    · rw [mass,if_pos w,mass,if_pos (w.back r.red.lam)]; omega
    rw [massZero.mpr w]; omega
  have both {b d a t} (r : Par b d) (q : Par a t) (l : mass 0 d ≤ mass 0 b)
      (k : mass 0 t ≤ mass 0 a) : mass 0 (ap d t) ≤ mass 0 (ap b a) := by
    by_cases w : Sol (ap d t)
    · rw [mass,if_pos w,mass,if_pos (w.back (r.red.ap q.red))]; omega
    rw [massZero.mpr w]; omega
  induction p with
  | var => exact Nat.le_refl _
  | abs r i => exact left r.par i
  | app r q i j => exact both r.par q.par i j
  | @beta b d a t k r q i j =>
    by_cases z : Sol (inst d t)
    · exact Nat.le_trans (s (g.step k r.par q.par) (z.back (.beta _ _)))
        (both (.lam r.par) q.par (left r.par i) j)
    rw [massZero.mpr z]; omega

theorem Nonincreasing.path (s : Nonincreasing g) (p : g.Path x y) : mass 0 y ≤ mass 0 x := by
  induction p with
  | nil => exact Nat.le_refl _
  | next k _ i => exact Nat.le_trans i (s.dev k)

/-- A minimum in the family of failed spans. It need only be
    minimal among the other failed spans, not among all reducts. -/
theorem larger (s : h.Down) (p : Rule.Problem g h y) :
    ∃ x y z, Rule.Fails g h x y z ∧ mass 0 x < mass 0 y ∧ mass 0 y < mass 0 z := by
  obtain ⟨a,i,_⟩ := chooseNat (mass 0) (Rule.Problem g h) p
  let Q (r : List Nat) := ∃ t, Rule.Problem g h t ∧ mass 0 t ≤ mass 0 a ∧ r = charges t
  have width : ∀ r, Q r → r.length ≤ mass 0 a := by
    rintro _ ⟨y,_,e,rfl⟩
    rwa [charges_length]
  obtain ⟨_,⟨y,⟨x,z,d⟩,u,rfl⟩,min⟩ := chooseList _ Q (l := charges a)
    ⟨a,i,Nat.le_refl _,rfl⟩ width
  refine ⟨_,_,_,d,?_,?_⟩
  · exact (compareMass 0 d.1.1).resolve_right (fun w => d.2 ⟨0,w.2⟩)
  apply Nat.lt_of_not_ge
  intro e
  have w := Nat.le_trans e u
  have twin := ((charges_red d.1.2.2.red).resolve_left
    (min _ ⟨z,d.slide s,w,rfl⟩)).1
  have eq : Sync x y := (History.oneArm d.1.1 d.1.2.1.red (.refl _) (forgetTwin twin)
    (.inr (.nil _))).1
  exact d.2 eq

theorem single (l : Approx x y) (p : g.Path x t) (q : h.Path y u)
    (r : Approx u t) (k : h.Down) (c : Nonincreasing g ∨ Nonincreasing h) :
    Sync x y ∧ Sync u t := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,_,d,e,i⟩ := larger k (Rule.close l p q r k no)
  rcases c with a|b
  · have := a.path d.1.2.1
    omega
  exact Nat.not_lt_of_ge (b.path d.1.2.2) i


def Grows (b a : Tm) :=
  Sol (ap (lam b) a) ∧ mass 0 (ap (lam b) a) < mass 0 (inst b a)

/-- A potential increase after one outside substitution, arbitrary
    internal reductions, and pruning on the solvable part. -/
def Potential (b a : Tm) :=
  ∃ s d t f x, Red (sub (up s) b) d ∧ Red (sub s a) t ∧
    Approx f d ∧ Approx x t ∧ Grows f x

theorem Grows.count (p : Grows b a) :
    2 ≤ occurrences 0 b ∧ 2 ≤ mass 0 a ∧ 5 ≤ occurrences 0 b + mass 0 a := by
  obtain ⟨s,e⟩ := p
  rw [mass,if_pos s,mass,if_pos s.left] at e
  have d := subBound (c := 0) (s := push a Tm.v) (k := 0) (n := mass 0 a) b (by
    intro i
    cases i <;> simp [push,mass])
  unfold inst at e
  have k : mass 0 a < occurrences 0 b * (mass 0 a - 1) := by omega
  have lo : 2 ≤ mass 0 a := by
    apply Nat.le_of_not_lt; intro n
    rw [show mass 0 a - 1 = 0 by omega,Nat.mul_zero] at k
    omega
  cases r : occurrences 0 b with
  | zero => rw [r,Nat.zero_mul] at k; omega
  | succ n =>
    rw [r,Nat.succ_mul] at k
    by_cases z : n = 0
    · subst n; rw [Nat.zero_mul] at k; omega
    by_cases v : n = 1
    · subst n; rw [Nat.one_mul] at k; omega
    omega

private theorem mono {i : Nat} (l : Approx x y) : occurrences i x ≤ occurrences i y := by
  induction l generalizing i with
  | var => exact Nat.le_refl _
  | @erase x _ d =>
    cases x with
    | v => exact (d (.var _ _)).elim
    | ap | lam => rw [occurrences,if_neg d]; omega
  | @abs b d e h =>
    by_cases k : Sol (lam b)
    · rw [occurrences,if_pos k,occurrences,if_pos ((Shape.abs e).sol k)]; exact h
    rw [occurrences,if_neg k]; omega
  | @app f g a b e t h j =>
    by_cases k : Sol (ap f a)
    · rw [occurrences,if_pos k,occurrences,if_pos ((Shape.app e t).sol k)]
      exact Nat.add_le_add h j
    rw [occurrences,if_neg k]; omega

/-- The two numerical lower bounds can already be read in the
    unpruned, internally reduced instance. -/
theorem Potential.instance (h : Potential b a) :
    ∃ s d t, Red (sub (up s) b) d ∧ Red (sub s a) t ∧ Sol (ap (lam d) t) ∧
      2 ≤ occurrences 0 d ∧ 2 ≤ mass 0 t ∧ 5 ≤ occurrences 0 d + mass 0 t := by
  obtain ⟨s,d,t,f,x,p,q,i,j,k⟩ := h
  refine ⟨_,_,_,p,q,(Shape.app (.abs i) j).sol k.1,?_⟩
  obtain ⟨_,_,_⟩ := k.count
  have := mono (i := 0) i
  rcases compareMass 0 j with e|⟨e,_⟩ <;> omega

private theorem inherited (k : ¬ Potential b a) (p : Par b d) (q : Par a t) :
    ¬ Potential d t := by
  rintro ⟨s,_,_,_,_,f,g,i,j,h⟩
  apply k
  exact ⟨s,_,_,_,_,(p.red.mapSub (fun _ => .refl _)).trans f,
    (q.red.mapSub (fun _ => .refl _)).trans g,i,j,h⟩

private theorem outside (k : ¬ Potential b a) (r : Env) :
    ¬ Potential (sub (up r) b) (sub r a) := by
  rintro ⟨s,_,_,_,_,f,g,i,j,h⟩
  have eq : (fun i => sub (up s) (up r i)) = up (fun i => sub s (r i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact sub_wk _ _
  rw [sub_sub,eq] at f
  rw [sub_sub] at g
  exact k ⟨_,_,_,_,_,f,g,i,j,h⟩

def limited : Rule := ⟨fun b a => ¬ Potential b a,inherited,outside⟩

theorem down : limited.Down := by
  intro b d a t i j _ c
  rintro ⟨s,_,_,_,_,p,q,e,f,k⟩
  obtain ⟨_,v,g⟩ := followLeft (i.mapSub (s := up s) (r := up s) (fun _ => .refl _ _)) p
  obtain ⟨_,w,h⟩ := followLeft (j.mapSub (s := s) (r := s) (fun _ => .refl _ _)) q
  exact c ⟨_,_,_,_,_,v,w,approxTrans e g,approxTrans f h,k⟩

theorem nonincreasing : Nonincreasing limited := by
  intro b a k s
  apply Nat.le_of_not_gt
  intro e
  have j : up Tm.v = Tm.v := by funext i; cases i <;> rfl
  apply k
  refine ⟨Tm.v,b,a,b,a,?_,?_,.refl _ _,.refl _ _,s,e⟩
  · rw [j,sub_id]; exact .refl _
  rw [sub_id]; exact .refl _

theorem restrictions (l : Approx x y) (p : Red x t) (q : Red y u)
    (r : Approx u t) (c : limited.Path x t ∨ limited.Path y u) :
    Sync x y ∧ Sync u t := by
  rcases c with f|g
  · exact single l f (Rule.unrestricted q) r Rule.anyDown (.inl nonincreasing)
  exact single l (Rule.unrestricted p) g r down (.inr nonincreasing)

variable {ps qs : List Contraction}

/-- For the path from the smaller source, growth occurs on a
    full instance, without even the final pruning. -/
theorem trace (l : Approx x y) (p : Serial x ps t) (q : Serial y qs u)
    (r : Approx u t) (bad : ¬ (Sync x y ∧ Sync u t)) :
    (∃ c ∈ ps, ∃ b a, InstanceOf c b a ∧ Grows b a) ∧
    (∃ c ∈ qs, Potential c.body c.arg) := by
  constructor
  · apply Classical.byContradiction
    intro h
    have k : Nonincreasing (generated ps) := by
      rintro b a ⟨c,e,i⟩ s
      exact Nat.le_of_not_gt fun g => h ⟨_,e,_,_,i,s,g⟩
    exact bad (single l p.generatedPath (Rule.unrestricted q.red) r Rule.anyDown (.inl k))
  apply Classical.byContradiction
  intro h
  exact bad (restrictions l p.red q.red r (.inr (q.within (fun c e d => h ⟨c,e,d⟩))))

private theorem fixed (d : OneRedex.Normal t) (r : Red t u) : t = u := by
  induction r with
  | refl => rfl
  | step a _ i =>
    cases NormalTest.fixed d a
    exact i d

theorem supply (b) : limited.use b ident := by
  intro e
  obtain ⟨s,d,t,_,r,_,_,k,_⟩ := Potential.instance e
  rw [ci.fixed] at r
  cases fixed (.abs (.var _)) r
  simp [mass] at k
  split at k <;> omega

theorem feed (a) : limited.use (ap (v 0) ident) a := by
  intro e
  obtain ⟨s,d,t,r,_,_,k,_⟩ := Potential.instance e
  rw [sub,ci.fixed] at r
  change Red (ap (v 0) ident) d at r
  cases fixed (.app (.var _) (.var _) (.abs (.var _))) r
  simp [occurrences] at k
  split at k <;> omega

theorem identity (a) : limited.use (v 0) a := by
  intro e
  obtain ⟨s,d,t,r,_,_,k,_⟩ := Potential.instance e
  change Red (v 0) d at r
  cases Rule.variableFixed r
  simp [occurrences] at k

theorem unused (a b) : limited.use (wk b) a := by
  intro e
  obtain ⟨s,d,t,r,_,_,k,_⟩ := Potential.instance e
  rw [sub_wk] at r
  have idle {x y} (h : Red x y) (i : Rule.Idle 0 x) : Rule.Idle 0 y := by
    induction h with
    | refl => exact i
    | step p _ j => exact j (i.step p)
  have j := idle r (.unused _)
  have aux {d n} (j : Rule.Idle n d) : occurrences n d = 0 := by
    induction j with
    | dead e =>
      rename_i n x
      cases x with
      | v => exact (e (.var _ _)).elim
      | lam | ap => rw [occurrences,if_neg e]
    | var i => simp [occurrences,i]
    | abs _ i => simp [occurrences,i]
    | app _ _ i j => simp [occurrences,i,j]
  rw [aux j] at k
  omega

open FixedOperator

theorem crossing (b) : limited.Path (ap D (lam b)) (inst b ident) :=
  .next (.beta (feed _) (.refl _ _) (.refl _ _))
    (.next (.beta (supply _) (.refl _ _) (.refl _ _)) (.nil _))

/-- Every list of individual contractions includes a site with
    potential growth. -/
def Needs (x t : Tm) :=
  ∀ ps, Serial x ps t → ∃ c ∈ ps, Potential c.body c.arg

theorem needs (h : ¬ limited.Path x t) : Needs x t := by
  intro ps p
  apply Classical.byContradiction
  intro k
  exact h (p.within fun c e d => k ⟨c,e,d⟩)

private theorem endpoints {l r z : Tm} (p : Red x l) (q : Red x r)
    (i : Approx l z) (j : Approx z r) (bad : ¬ H x z) :
    (¬ limited.Path x l) ∧ (¬ limited.Path x r) := by
  have h (k : limited.Path x r ∨ limited.Path x l) : False := by
    have s := (restrictions (.refl _ _) q p (approxTrans i j) k).2
    exact bad (p.eqH.trans (s.interval i j).eqH)
  exact ⟨fun e => h (.inr e),fun e => h (.inl e)⟩

theorem earlier {b z l r : Tm} {forward : Bool}
    (m : if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a))
    (p : Red a l) (q : Red b r) (i : Approx l z) (j : Approx z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    if forward then Needs a l else Needs b r := by
  have f : Approx (ap D l) (ap D z) := .app (.refl _ _) i
  have g : Approx (ap D z) (ap D r) := .app (.refl _ _) j
  cases forward with
  | true =>
    have h := (endpoints p.apR (m.red.trans q.apR) f g bad).1
    exact needs fun k => h ((Rule.Path.nil D).app k)
  | false =>
    have h := (endpoints (m.red.trans p.apR) q.apR f g
      (fun e => bad (m.red.eqH.symm.trans e))).2
    exact needs fun k => h ((Rule.Path.nil D).app k)

/-- When the earlier operator is exposed, both argument reductions
    must include a potentially growing step on every list. -/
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

private theorem atI (h : limited.Path x y) : limited.Path (inst x ident) (inst y ident) := by
  induction h with
  | nil => exact .nil _
  | next p _ i => exact .next (p.mapSub (fun _ => .refl _ _)) i

/-- Apply the one-arm obstruction separately to both open slices.
    Their common source appears after supplying the shared I. -/
theorem slices {b z l r : Tm} (s : Sol (ap D a)) (m : Turns 2 (ap D a) (ap D b))
    (p : Red a l) (q : Red b r) (i : Approx l z) (j : Approx z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    ∃ v w x y u, Input v ∧ Red a (lam (inst w v)) ∧ Red b (lam (right w)) ∧
      Red (inst w v) x ∧ Red z (lam u) ∧ Red (right w) y ∧ Approx x u ∧ Approx u y ∧
      Needs (inst w v) x ∧ Needs (right w) y := by
  obtain ⟨v,w,x,y,u,h,la,lb,f,k,g,t,e⟩ := TwoEvent.slices s m p q i j
  refine ⟨_,_,_,_,_,h,la,lb,f,k,g,t,e,?_⟩
  have step {x y : Tm} (p : Red x y) : Red (inst x ident) (inst y ident) :=
    p.mapSub (fun _ => .refl _)
  have r' := step g
  rw [← diagonal h] at r'
  have ne : ¬ H (inst (inst w v) ident) (inst u ident) := by
    intro c
    exact bad ((la.apR.trans (crossing _).red).eqH.trans
      (c.trans (k.apR.trans (crossing _).red).eqH.symm))
  obtain ⟨n,d⟩ := endpoints (step f) r' (t.plug (.refl _ _)) (e.plug (.refl _ _)) ne
  rw [diagonal h] at d
  exact ⟨needs fun c => n (atI c),needs fun c => d (atI c)⟩

/-- The original later path need not itself start at the exposed
    source. Refine the two endpoints and the middle together. -/
theorem refineBoth {b z l r : Tm} {forward : Bool}
    (m : if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a))
    (p : Red a l) (q : Red b r) (i : Approx l z) (j : Approx z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    ∃ a' b' d l' z' r', Red a a' ∧ Red b b' ∧
      (if forward then a' = lam d ∧ inst d ident = ap D b'
        else b' = lam d ∧ inst d ident = ap D a') ∧
      Red a' l' ∧ Red z z' ∧ Red b' r' ∧ Approx l' z' ∧ Approx z' r' ∧
      (¬ H (ap D a') (ap D z')) ∧ Needs a' l' ∧ Needs b' r' := by
  have shape {a b} (m : Turns 2 (ap D a) (ap D b)) :
      ∃ d, Red a (lam d) ∧ inst d ident = ap D b := by
    obtain ⟨_,v,t,h,k,rfl⟩ := TwoEvent.origin m
    refine ⟨_,k.red,?_⟩
    rcases h with rfl|rfl <;> rfl
  have start : ∃ a' b' d, Red a a' ∧ Red b b' ∧
      (if forward then a' = lam d ∧ inst d ident = ap D b'
        else b' = lam d ∧ inst d ident = ap D a') := by
    cases forward with
    | true =>
      obtain ⟨_,e,v⟩ := shape m
      exact ⟨_,_,_,e,.refl _,rfl,v⟩
    | false =>
      obtain ⟨_,e,v⟩ := shape m
      exact ⟨_,_,_,.refl _,e,rfl,v⟩
  obtain ⟨a',b',d,x,y,f⟩ := start
  obtain ⟨_,z',_,e,t,u,g,k⟩ := refineInterval p i j q x y
  have ne : ¬ H (ap D a') (ap D z') := fun c => bad (x.apR.eqH.trans (c.trans t.apR.eqH.symm))
  refine ⟨_,_,_,_,_,_,x,y,f,e,t,u,g,k,ne,?_⟩
  apply exposed (d := d) (forward := forward) _ _ e u g k ne
  · cases forward <;> exact And.right f
  cases forward <;> exact And.left f

end RangeH.Marks.Clock.TwoEvent.Growth
