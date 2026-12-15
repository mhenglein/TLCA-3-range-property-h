import extension.TwoEventAbsorb

/- A duplicated argument may be tested after supplying the outside
   variables. All occurrences, including those below binders, can
   move back to the single formal parameter. -/
namespace RangeH.Marks.Clock.TwoEvent.Absorb
open Tm Frontier FixedOperator

variable {x y z a b t u d m l r : Tm} {s q e : Env}

theorem Atom.weaken (k : Atom s x) : Atom (up s) (wk x) := by
  intro t h w
  obtain ⟨p,v⟩ := undoRen (s := Nat.pred) (fun _ => rfl) h
  have eq := v.eqH.uniform (up s)
  rw [sub_wk] at eq
  have l := k p (Sol.pullRen (eq.sol w))
  rw [sub_wk]
  exact eq.trans (l.mapRen _)

theorem Atom.plain (s) (h : Indivisible x) : Atom s x :=
  fun _ p v => (h _ p (Sol.pull v)).uniform _

theorem Atom.var (s i) : Atom s (v i) := plain _ (variableIndivisible _)

theorem Atom.ident (s) : Atom s RangeH.ident :=
  plain _ (lambdaIndivisible (variableIndivisible _))

private theorem upEq {r : Env} (h : ∀ i, H (sub s (q i)) (sub e (r i))) :
    ∀ i, H (sub (up s) (up q i)) (sub (up e) (up r i)) := by
  intro i
  cases i with
  | zero => exact .refl _
  | succ i =>
    change H (sub (up s) (wk _)) (sub (up e) (wk _))
    rw [sub_wk,sub_wk]
    exact (h _).mapRen _

theorem separate (t) {p r : Env} (a : ∀ i, Atom s (p i))
    (h : ∀ i, H (sub s (p i)) (sub q (r i))) :
    Move s (sub p t) q (sub r t) := by
  induction t generalizing s q p r with
  | v i => exact .atom (a i) (h i)
  | ap _ _ i j => exact .app (i a h) (j a h)
  | lam _ i =>
    refine .abs (i (p := up p) (r := up r) ?_ (upEq h))
    intro j
    cases j with
    | zero => exact .var _ _
    | succ => exact (a _).weaken

theorem expand (h : Atom s a) (b : Tm) :
    Move s (inst b a) s (ap (lam b) a) := by
  have p : Move s (inst b a) (push (sub s a) s) (sub v b) := by
    apply separate
    · intro i
      cases i with
      | zero => exact h
      | succ => exact .var _ _
    intro i
    cases i <;> exact .refl _
  rw [sub_id] at p
  exact p.trans (.bind b a)

def Reversible (s : Env) (x y : Tm) := Move s y s x

theorem crossing (a b : Tm) (s : Env) (h : uses 0 b ≤ 1 ∨ Atom s a) :
    Reversible s (ap (lam b) a) (inst b a) := by
  rcases h with h|h
  · exact .carry (.expand (.inl h))
  exact expand h _

def supply := push ident v

theorem diagonalMoves (w) (h : Input d) :
    Move supply (right w) supply (inst w d) ∧ Move supply (inst w d) supply (right w) := by
  have g (i) : H (sub supply (up supply i)) (sub supply (push d v i)) := by
    cases i with
    | zero => change H ident (inst d ident); rw [h.plug]; exact .refl _
    | succ i => cases i <;> exact .refl _
  constructor
  · apply separate (p := up supply) (r := push d v) w _ g
    intro i
    cases i with
    | zero => exact .var _ _
    | succ i =>
      cases i with
      | zero => exact .ident _
      | succ => exact .var _ _
  apply separate (p := push d v) (r := up supply) w _ (fun i => (g i).symm)
  intro i
  cases i with
  | zero =>
    rcases h with rfl|rfl
    · exact .ident _
    exact .var _ _
  | succ => exact .var _ _

private theorem read (r : Red a (lam b)) :
    H (ap D a) (sub supply b) :=
  (H.beta (ap (v 0) ident) a).trans (r.apL.eqH.trans (H.beta _ _))

theorem slices (s : Sol (ap D a)) (h : Turns 2 (ap D a) (ap D b))
    (p : Red a l) (t : Red b r) (i : Approx l z) (j : Approx z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    ∃ d w x y u, Input d ∧ Red a (lam (inst w d)) ∧ Red b (lam (right w)) ∧
      Red (inst w d) x ∧ Red z (lam u) ∧ Red (right w) y ∧ Approx x u ∧ Approx u y ∧
      ¬ Reversible supply (right w) y := by
  obtain ⟨d,w,x,y,u,h,v,t,f,k,g,e,l⟩ := TwoEvent.slices s h p t i j
  refine ⟨_,_,_,_,_,h,v,t,f,k,g,e,l,?_⟩
  intro m
  have r := Move.trans m ((diagonalMoves w h).1.trans (.carry (.red f)))
  exact bad ((read v).trans ((f.eqH.uniform supply).trans
    (r.eq.symm.trans ((r.squeeze e l).trans (read k).symm))))

end RangeH.Marks.Clock.TwoEvent.Absorb
