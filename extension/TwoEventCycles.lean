import extension.TwoEventDemand
import extension.ProjectRuns

/- Generalizing a free occurrence can discard part of a term.
   In a cycle with structural enlargement and forward reduction it
   cannot hide an effective beta step or a proper enlargement. -/
namespace RangeH.Marks.Clock.TwoEvent.Cycles
open Tm Frontier

/-- At depth d replace each free occurrence independently. An
    inserted term can even use the surrounding local binders. -/
inductive Instance : Nat → Tm → Tm → Prop where
  | same {d} (i) : Instance d (v i) (v i)
  | free {d i} (h : d ≤ i) (t) : Instance d (v i) t
  | abs {d x y} : Instance (d+1) x y → Instance d (lam x) (lam y)
  | app {d f g x y} : Instance d f g → Instance d x y → Instance d (ap f x) (ap g y)

variable {d k i m n : Nat} {x y z t u a b f g l r : Tm}
  {σ τ : Env} {xs ys : List Tm}

theorem Instance.refl (x d) : Instance d x x := by
  induction x generalizing d with
  | v => exact .same _
  | ap _ _ i j => exact .app (i _) (j _)
  | lam _ i => exact .abs (i _)

private theorem Instance.renamed (e : Instance d x y) {s : Nat → Nat}
    (h : ∀ i, d ≤ i → k ≤ s i) : Instance k (ren s x) (ren s y) := by
  induction e generalizing k s with
  | same => exact .same _
  | free p => exact .free (h _ p) _
  | app _ _ i j => exact .app (i h) (j h)
  | abs _ i =>
    refine .abs (i (s := inc s) ?_)
    intro n p
    cases n with
    | zero => omega
    | succ => exact Nat.succ_le_succ (h _ (Nat.le_of_succ_le_succ p))

private theorem Instance.substitute (e : Instance d x y)
    (h : ∀ i, Instance k (σ i) (τ i)) (w : ∀ i, d ≤ i → ∃ j, k ≤ j ∧ σ i = v j) :
    Instance k (sub σ x) (sub τ y) := by
  induction e generalizing k σ τ with
  | same => exact h _
  | free p =>
    obtain ⟨_,q,g⟩ := w _ p
    rw [sub,g]
    exact .free q _
  | app _ _ i j => exact .app (i h w) (j h w)
  | @abs d _ _ _ i =>
    apply Instance.abs
    apply i (σ := up σ) (τ := up τ)
    · intro n
      cases n with
      | zero => exact .same _
      | succ n => exact (h n).renamed (s := Nat.succ) (fun _ g => Nat.succ_le_succ g)
    intro n p
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨j,q,g⟩ := w n (Nat.le_of_succ_le_succ p)
      exact ⟨j+1,Nat.succ_le_succ q,by change wk (σ n) = _; rw [g]; rfl⟩

theorem Instance.supply (t : Tm) (σ : Env) : Instance 0 t (sub σ t) := by
  have k := (Instance.refl t 0).substitute (σ := v) (τ := σ) (k := 0)
    (fun _ => .free (Nat.zero_le _) _) (fun i _ => ⟨_,Nat.zero_le i,rfl⟩)
  rwa [sub_id] at k

private theorem Instance.plug (p : Instance (d+1) x y) (e : Instance d a b) :
    Instance d (inst x a) (inst y b) := by
  refine p.substitute (σ := push a v) (τ := push b v) ?_ ?_
  · intro i; cases i with
    | zero => exact e
    | succ => exact .same _
  intro i h
  cases i with
  | zero => omega
  | succ => exact ⟨_,Nat.le_of_succ_le_succ h,rfl⟩

private theorem Instance.eval (h : Eval y ys) (e : Instance d x y)
    (s : Stack (Instance d) xs ys) : Eval x xs := by
  induction h generalizing x d xs with
  | var => cases e <;> exact .var _ _
  | app _ i =>
    cases e with
    | free => exact .var _ _
    | app a b => exact .app (i a (.cons b s))
  | pop _ i =>
    cases e with
    | free => exact .var _ _
    | abs e =>
      cases s with | cons a b => exact .pop (i (e.plug a) b)
  | under _ i =>
    cases s
    cases e with
    | free => exact .var _ _
    | abs e => exact .under (i e .nil)

private theorem Instance.turn (p : Turn x z) (e : Instance d x y) :
    ∃ w, Turn y w ∧ Instance d z w := by
  induction p generalizing y with
  | beta =>
    cases e with | app f a =>
    cases f with | abs b =>
    exact ⟨_,.beta _ _,b.plug a⟩
  | more _ _ i j =>
    cases e with | app f a =>
    obtain ⟨_,p,h⟩ := i f
    obtain ⟨_,q,k⟩ := j (.app h a)
    exact ⟨_,.more p q,k⟩

private theorem Instance.turns (p : Turns n x z) (e : Instance d x y) :
    ∃ w, Turns n y w := by
  induction p generalizing y with
  | nil => exact ⟨_,.nil _⟩
  | next p _ i =>
    obtain ⟨_,q,h⟩ := e.turn p
    obtain ⟨_,k⟩ := i h
    exact ⟨_,.next q k⟩

/-- Generalization is allowed in the direction from an instance
    to its template. It does not assert any comparison in Below. -/
inductive Walk : Tm → Tm → Prop where
  | beta {x y : Tm} : Red x y → Walk x y
  | fill {x y : Tm} : Approx x y → Walk x y
  | general {x y : Tm} : Instance 0 y x → Walk x y
  | trans {x y z : Tm} : Walk x y → Walk y z → Walk x z

theorem Walk.sol (p : Walk x y) (s : Sol x) : Sol y := by
  induction p with
  | beta q => exact s.fwd q
  | fill q => exact q.sol s
  | general q => exact q.eval s .nil
  | trans _ _ i j => exact j (i s)

private theorem budget (p : Complete n x z) (q : Turns m x t) : m ≤ n := by
  induction q generalizing n with
  | nil => exact Nat.zero_le _
  | next h _ i =>
    obtain ⟨r,d⟩ := p
    cases r with
    | nil => exact (d _ h).elim
    | next l u =>
      cases h.unique l
      exact Nat.succ_le_succ (i ⟨u,d⟩)

theorem Walk.falls (p : Walk x y) (s : Sol x) (h : Complete n x u) (l : Complete m y z) :
    m ≤ n := by
  induction p generalizing m n u z with
  | beta p => exact (h.project s p l).2.1
  | fill p => exact Nat.le_of_eq (h.transport l p s).1.symm
  | general p =>
    obtain ⟨_,r⟩ := p.turns l.1
    exact budget h r
  | trans p _ i j =>
    obtain ⟨_,_,k⟩ := completeExists (p.sol s)
    exact Nat.le_trans (j (p.sol s) k l) (i s h k)

private theorem widen (p : Instance d x y) (h : k ≤ d) : Instance k x y := by
  induction p generalizing k with
  | same => exact .same _
  | free e => exact .free (Nat.le_trans h e) _
  | abs _ i => exact .abs (i (Nat.succ_le_succ h))
  | app _ _ i j => exact .app (i h) (j h)

private inductive Split : Tm → Tm → Prop where
  | var (x : Tm) (i : Nat) : Split x (v i)
  | abs {x y : Tm} : Walk x y → Split (lam x) (lam y)
  | app {f g x y : Tm} : Walk f g → Walk x y → Split (ap f x) (ap g y)

private theorem Split.trans (p : Split x y) (q : Split y z) : Split x z := by
  cases q with
  | var => exact .var _ _
  | abs h => cases p with | abs p => exact .abs (p.trans h)
  | app h k => cases p with | app a b => exact .app (a.trans h) (b.trans k)

private theorem Walk.split (p : Walk x y) (s : Sol x) (h : Complete n x u)
    (l : Complete n y z) : Split x y := by
  induction p generalizing n u z with
  | @beta x y r =>
    have a := (h.project s r l).2.2 rfl
    cases x with
    | v => rw [Rule.variableFixed r]; exact .var _ _
    | lam =>
      obtain ⟨_,rfl,g⟩ := Guard.splitLam r
      exact .abs (.beta g)
    | ap =>
      obtain ⟨_,_,rfl,f,g⟩ := a rfl
      exact .app (.beta f) (.beta g)
  | fill p =>
    cases p with
    | erase d => exact (d s).elim
    | var => exact .var _ _
    | abs g => exact .abs (.fill g)
    | app g a => exact .app (.fill g) (.fill a)
  | general p =>
    cases p with
    | same | free => exact .var _ _
    | abs e => exact .abs (.general (widen e (Nat.zero_le _)))
    | app a b => exact .app (.general a) (.general b)
  | trans p q i j =>
    obtain ⟨_,_,e⟩ := completeExists (p.sol s)
    cases Nat.le_antisymm (p.falls s h e) (q.falls (p.sol s) e l)
    exact (i s h e).trans (j (p.sol s) e l)

private theorem ordinary (p : Red x y ∨ Approx x y) : Walk x y :=
  p.elim Walk.beta Walk.fill

/-- Every ordinary edge of a cycle matches in both directions.
    The rest of the cycle can abstract unrelated subterms into
    fresh variables, even using the same name for several holes. -/
theorem rigid (p : Red x y ∨ Approx x y) (q : Walk y x) : Twin x y := by
  by_cases s : Sol x
  case neg => exact .erase s (fun _ h => s (q.sol h))
  induction x generalizing y with
  | v =>
    rcases p with p|p
    · rw [Rule.variableFixed p]; exact .var _
    cases p with
    | erase e => exact (e s).elim
    | var => exact .var _
  | @lam x i =>
    obtain ⟨_,_,h⟩ := completeExists s
    have r := ordinary p
    have a := r.sol s
    obtain ⟨_,_,k⟩ := completeExists a
    cases Nat.le_antisymm (r.falls s h k) (q.falls a k h)
    cases q.split a k h with | abs u =>
    cases s with | under s =>
    refine .abs (i ?_ u s)
    rcases p with p|p
    · obtain ⟨_,e,l⟩ := Guard.splitLam p
      cases e
      exact .inl l
    cases p with
    | erase e => exact (e (.under s)).elim
    | abs p => exact .inr p
  | @ap f x i j =>
    obtain ⟨_,_,h⟩ := completeExists s
    have r := ordinary p
    have a := r.sol s
    obtain ⟨_,_,k⟩ := completeExists a
    cases Nat.le_antisymm (r.falls s h k) (q.falls a k h)
    cases q.split a k h with | @app g _ y _ l t =>
    have b : (Red f g ∨ Approx f g) ∧ (Red x y ∨ Approx x y) := by
      rcases p with p|p
      · obtain ⟨_,_,e,d,w⟩ := (h.project s p k).2.2 rfl rfl
        cases e
        exact ⟨.inl d,.inl w⟩
      cases p with
      | erase e => exact (e s).elim
      | app e d => exact ⟨.inr e,.inr d⟩
    refine .app (i b.1 l s.left) ?_
    by_cases v : Sol x
    · exact j b.2 t v
    exact .erase v (fun _ h => v (t.sol h))

/-- The intermediate can lie anywhere on the ordinary structural
    part of the cycle. -/
theorem interval (p : Red x l) (i : Approx l z) (j : Approx z r)
    (b : Walk r x) : Twin x l ∧ Twin l z ∧ Twin z r := by
  exact ⟨rigid (.inl p) ((Walk.fill i).trans ((Walk.fill j).trans b)),
    rigid (.inr i) ((Walk.fill j).trans (b.trans (.beta p))),
    rigid (.inr j) (b.trans ((Walk.beta p).trans (.fill i)))⟩

/-- Even a reduction fitting below an independently refilled
    instance of its own source leaves all live syntax unchanged. -/
theorem self (p : Red x l) (i : Approx l r) (h : Instance 0 x r) :
    Twin x l ∧ Twin l r := by
  have k := interval p i (.refl _ _) (.general h)
  exact ⟨k.1,k.2.1⟩

/-- A solvable open call cannot make a nontrivial recursive
    expansion into a call of the same operator. -/
theorem argument (s : Sol (ap f (v i))) (p : Red (ap f (v i)) l)
    (h : Approx l (ap f a)) : a = v i := by
  have e := self p h (.app (.refl _ _) (.free (Nat.zero_le _) _))
  cases e.1.trans e.2 with
  | erase d => exact (d s).elim
  | app _ j =>
    cases j with
    | erase d => exact (d (.var _ _)).elim
    | var => rfl

private theorem diagonalTemplate (w : Tm) : Instance 0 (inst w (v 0)) (right w) := by
  refine (Instance.refl w 0).substitute (σ := push (v 0) v)
    (τ := up (push ident v)) ?_ ?_
  · intro i
    cases i <;> exact .free (Nat.zero_le _) _
  intro i _
  cases i <;> exact ⟨_,Nat.zero_le _,rfl⟩

/-- The open diagonal slice may reduce arbitrarily on the left.
    On the right allow a walk from the enlarged endpoint back to
    W(I,u), including a reduction in that direction. -/
theorem diagonalInterval {w : Tm} (p : Red (inst w (v 0)) l)
    (i : Approx l z) (j : Approx z r) (b : Walk r (right w)) :
    Twin (inst w (v 0)) l ∧ Twin l z ∧ Twin z r :=
  interval p i j (b.trans (.general (diagonalTemplate w)))

open FixedOperator in
/-- A strict test excludes every walk from the larger exposed
    body to the smaller one, even after supplying I. -/
theorem obstruction (p : Red a (lam x)) (q : Red z (lam u))
    (i : Approx x u) (j : Approx u y) (bad : ¬ H (ap D a) (ap D z)) :
    ¬ Walk y x ∧ ¬ Walk (inst y ident) (inst x ident) := by
  have read {a b} (h : Red a (lam b)) : H (ap D a) (inst b ident) :=
    (H.beta (ap (v 0) ident) a).trans (h.apL.eqH.trans (H.beta _ _))
  constructor
  · intro w
    have h := rigid (.inr i) ((Walk.fill j).trans w)
    exact bad (p.apR.eqH.trans ((H.app (.refl _) (.abs h.eqH)).trans q.apR.eqH.symm))
  intro w
  have h := rigid (.inr (i.plug (.refl _ _))) ((Walk.fill (j.plug (.refl _ _))).trans w)
  exact bad ((read p).trans (h.eqH.trans (read q).symm))

end RangeH.Marks.Clock.TwoEvent.Cycles
