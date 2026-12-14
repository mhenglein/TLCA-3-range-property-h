import extension.FixedInputs
import extension.Protection

/- Every closed term can be represented by a normal form used twice
   in a single redex. One use checks every position of the code, and
   the other runs it. No proper pruning of the source is solvable. -/
namespace RangeH.Marks.OneRedex
open Tm Frontier

def enc (k : Nat) : Tm → Tm
  | v i => v i
  | ap f a => ap (enc k f) (enc k a)
  | lam b => ap (v k) (lam (enc (k+1) b))

def code (t) := lam (enc 0 t)
def test := lam (ap (v 0) ident)
def body := ap (ap (v 0) test) (ap (v 0) ident)
def source (t) := ap (lam body) (code t)
def result (t) := ap (ap (code t) test) (ap (code t) ident)

variable {a b f t u w : Tm} {k : Nat} {s : Env}

theorem codeClosed (p : Closed t) : Closed (code t) := by
  have more {t k} (h : Bdd k t) : Bdd (k+1) (enc k t) := by
    induction t generalizing k with
    | v => exact Nat.lt_succ_of_lt h
    | ap _ _ ih ik => exact ⟨ih h.1,ik h.2⟩
    | lam _ ih => exact ⟨Nat.lt_succ_self _,ih h⟩
  exact more p

theorem sourceClosed (p : Closed t) : Closed (source t) :=
  ⟨by simp [body,test,ident,Bdd],codeClosed p⟩

inductive Normal : Tm → Prop where
  | var (i) : Normal (v i)
  | abs {b : Tm} : Normal b → Normal (lam b)
  | app {f a : Tm} : Neutral f → Normal f → Normal a → Normal (ap f a)

theorem codeNormal (t) : Normal (code t) := by
  have h (t k) : Neutral (enc k t) ∧ Normal (enc k t) := by
    induction t generalizing k with
    | v => exact ⟨.var _,.var _⟩
    | ap _ _ ih ik => exact ⟨.app (ih k).1,.app (ih k).1 (ih k).2 (ik k).2⟩
    | lam _ ih => exact ⟨.app (.var _),.app (.var _) (.var _) (.abs (ih _).2)⟩
  exact .abs (h t 0).2

theorem driverNormal : Normal (lam body) :=
  .abs (.app (.app (.var _))
    (.app (.var _) (.var _) (.abs (.app (.var _) (.var _) (.abs (.var _)))))
    (.app (.var _) (.var _) (.abs (.var _))))

theorem step (t) : inst body (code t) = result t := rfl

private theorem runAux (p : Bdd k t) (h : ∀ i, i < k → s i = v i) (j : s k = ident) :
    Red (sub s (enc k t)) t := by
  induction t generalizing s k with
  | v i => rw [enc,sub,h _ p]; exact .refl _
  | ap _ _ ih ik => exact (ih p.1 h j).ap (ik p.2 h j)
  | lam b ih =>
    rw [enc,sub,sub,j]
    refine (Red.beta (v 0) _).trans (Red.lam (ih (k := k+1) (s := up s) p ?_ ?_))
    · intro i hi
      cases i with
      | zero => rfl
      | succ i => change wk (s i) = _; rw [h _ (Nat.lt_of_succ_lt_succ hi)]; rfl
    change wk (s k) = _
    rw [j]; rfl

theorem run (p : Closed t) : Red (ap (code t) ident) t :=
  (Red.beta _ _).trans (runAux (k := 0) p (fun _ h => by omega) rfl)

private theorem checkBinder (b s) :
    Red (ap test (lam (sub (up s) b))) (sub (push ident s) b) := by
  refine (Red.beta (ap (v 0) ident) _).trans ?_
  rw [← inst_up]
  exact Red.beta _ _

private theorem pushEq {k} {x : Tm} (h : ∀ i, i < k → s i = x) :
    ∀ i, i < k+1 → push x s i = x := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (Nat.lt_of_succ_lt_succ hi)

private theorem checkAux (p : Bdd k t) (h : ∀ i, i < k → s i = ident) (j : s k = test) :
    Red (sub s (enc k t)) ident := by
  induction t generalizing s k with
  | v i => rw [enc,sub,h _ p]; exact .refl _
  | ap _ _ ih ik =>
    exact ((ih p.1 h j).ap (ik p.2 h j)).trans (Red.beta (v 0) ident)
  | lam _ ih =>
    rw [enc,sub,sub,j,sub]
    exact (checkBinder _ _).trans (ih (k := k+1) p (pushEq h) j)

theorem check (p : Closed t) : Red (ap (code t) test) ident :=
  (Red.beta _ _).trans (checkAux (k := 0) p (fun _ h => by omega) rfl)

theorem executes (p : Closed t) : Red (result t) t :=
  ((check p).ap (run p)).trans (Red.beta (v 0) _)

theorem represents (p : Closed t) : Red (source t) t :=
  (Red.beta body (code t)).trans (executes p)

private theorem readAll (p : Bdd k t) (h : ∀ i, i < k → s i = ident) (j : s k = test)
    (q : Approx u (enc k t)) (z : Sol (sub s u)) : u = enc k t := by
  induction t generalizing s k u with
  | v i =>
    cases q with
    | erase n _ => exact (n (Sol.pull z)).elim
    | var => rfl
  | ap f a ih ik =>
    cases q with
    | erase n _ => exact (n (Sol.pull z)).elim
    | @app _ _ x _ l r =>
      rw [sub] at z
      have g := ih p.1 h j l z.left
      subst_vars
      have seen := z.fwd ((checkAux p.1 h j).ap (.refl _))
      rw [ik p.2 h j r (seen.fwd (Red.beta (v 0) _))]
      rfl
  | lam b ih =>
    cases q with
    | erase n _ => exact (n (Sol.pull z)).elim
    | app l r =>
      rw [sub] at z
      cases l with
      | erase n _ => exact (n (Sol.pull z.left)).elim
      | var =>
        rw [sub,j] at z
        have y := z.fwd (Red.beta (ap (v 0) ident) _)
        cases r with
        | erase n _ => exact (n (Sol.pull y.left)).elim
        | @abs u _ r =>
          have d := ih (k := k+1) p (pushEq h) j r (z.fwd (checkBinder u s))
          rw [d]; rfl

theorem checkExact (p : Closed t) (q : Approx a (code t)) (z : Sol (ap a test)) :
    a = code t := by
  cases q with
  | erase n _ => exact (n z.left).elim
  | abs q =>
    exact congrArg lam (readAll (k := 0) p (fun _ h => by omega) rfl q (z.fwd (Red.beta _ _)))

private def broken := lam (ap (v 0) bot)

private theorem emptyCheck (p : Bdd k t) (h : ∀ i, i < k → s i = bot)
    (j : s k = broken) : ¬ Sol (sub s (enc k t)) := by
  intro z
  induction t generalizing s k with
  | v i => rw [enc,sub,h _ p] at z; exact not_sol_bot z
  | ap _ _ ih _ => exact ih p.1 h j z.left
  | lam b ih =>
    rw [enc,sub,sub,j,sub] at z
    have y := z.fwd (Red.beta (ap (v 0) bot) _)
    have r := y.fwd (Red.beta (sub (up s) (enc (k+1) b)) bot)
    change Sol (inst (sub (up s) _) bot) at r
    rw [inst_up] at r
    exact ih (k := k+1) p (pushEq h) j r

private theorem emptyRun (p : Closed t) : ¬ Sol (ap (code t) bot) := by
  have aux {t} (p : Closed t) : ¬ Sol (inst (enc 0 t) bot) := by
    intro z
    induction t with
    | v i => exact Nat.not_lt_zero _ p
    | ap _ _ ih _ => exact ih p.1 z.left
    | lam => exact not_sol_bot z.left
  exact fun z => aux p (z.fwd (Red.beta _ _))

def Simple (x : Tm) := ∀ ⦃u⦄, Approx u x → u = x ∨ ¬ Sol u

theorem simpleVar (i) : Simple (v i) := by
  intro u e
  cases e with
  | erase n _ => exact .inr n
  | var => exact .inl rfl

theorem simpleAbs (p : Simple a) : Simple (lam a) := by
  intro u e
  cases e with
  | erase n _ => exact .inr n
  | abs e =>
    rcases p e with rfl|n
    · exact .inl rfl
    exact .inr (by intro h; cases h with | under h => exact n h)

theorem simpleI : Simple ident := simpleAbs (simpleVar _)

private theorem testChoice (p : Approx u test) :
    (¬ Sol u) ∨ u = test ∨ Twin u broken := by
  cases p with
  | erase n _ => exact .inl n
  | abs p =>
    cases p with
    | erase n _ => exact .inl (by intro h; cases h with | under h => exact n h)
    | app l r =>
      cases l with
      | erase n _ => exact .inl (by intro h; cases h with | under h => exact n (Sol.left h))
      | var =>
        rcases simpleI r with rfl|n
        · exact .inr (.inl rfl)
        exact .inr (.inr (.abs (.app (.refl _ _) (.erase n (fun _ => not_sol_bot)))))

private theorem testKeeps (p : Closed t) (q : Approx a (code t)) (i : Approx u (ap (v 0) test))
    (z : Sol (inst u a)) : u = ap (v 0) test ∧ a = code t := by
  cases i with
  | erase n _ => exact (n (Sol.pull z)).elim
  | @app _ _ x _ l r =>
    cases l with
    | erase n _ => exact (n (Sol.pull z).left).elim
    | var =>
      change Sol (ap a (inst x a)) at z
      have w := (Shape.app q (Shape.refl false _)).sol z
      rcases testChoice r with n|rfl|g
      · have e : Approx (inst x a) bot := .erase (fun j => n (Sol.pull j)) (by simp)
        exact (emptyRun p ((Shape.app (.refl _ _) e).sol w)).elim
      · exact ⟨rfl,checkExact p q z⟩
      have e := g.mapSub (s := push a v) (r := push a v) (fun _ => .refl _ _)
      have cb : Closed broken := by simp [broken,bot,delta,Bdd]
      rw [cb.fixed] at e
      have y := (Shape.app (.refl _ _) e).sol w
      exact (emptyCheck (k := 0) p (fun _ h => by omega) rfl (y.fwd (Red.beta _ _))).elim

private theorem runKeeps (p : Closed t) (q : Approx u (ap (v 0) ident))
    (z : Sol (inst u (code t))) : u = ap (v 0) ident := by
  cases q with
  | erase n _ => exact (n (Sol.pull z)).elim
  | @app _ _ x _ l r =>
    cases l with
    | erase n _ => exact (n (Sol.pull z).left).elim
    | var =>
      rcases simpleI r with rfl|h
      · rfl
      have e : Approx (inst x (code t)) bot := .erase (fun j => h (Sol.pull j)) (by simp)
      exact (emptyRun p ((Shape.app (.refl _ _) e).sol z)).elim

/-- No solvable pruning can even change the syntax of this source. -/
theorem rigid (p : Closed t) (e : Approx u (source t)) (z : Sol u) : u = source t := by
  cases e with
  | erase n _ => exact (n z).elim
  | app g r =>
    cases g with
    | erase n _ => exact (n z.left).elim
    | abs g =>
      have y := z.fwd (Red.beta _ _)
      cases g with
      | erase n _ => exact (n (Sol.pull y)).elim
      | app g j =>
        obtain ⟨rfl,rfl⟩ := testKeeps p r g y.left
        have q := y.fwd ((check p).ap (.refl _))
        rw [runKeeps p j (q.fwd (Red.beta (v 0) _))]
        rfl

theorem safe (p : Closed t) : Protected (source t) := by
  intro u e h
  by_cases z : Sol u
  · rw [rigid p e z]; exact .refl _
  exact .uns (fun w => z (belowSol h w)) z

/- Replace the last bound-variable occurrence in the second copy
   by Ω. Its immediate enclosing λ is now unsolvable. -/
def puncture (f) := lam (ap (enc 0 f) (ap (v 0) (lam bot)))
def top (f) := result (ap f ident)
def mixed (f) := ap (ap (code (ap f ident)) test) (ap (puncture f) ident)

theorem punctureClosed (p : Closed f) : Closed (puncture f) :=
  ⟨codeClosed p,Nat.zero_lt_succ _,Code.embed co _⟩

theorem mixedClosed (p : Closed f) : Closed (mixed f) :=
  ⟨⟨codeClosed ⟨p,ci⟩,by simp [test,ident,Bdd]⟩,punctureClosed p,ci⟩

theorem punctureApprox (f) : Approx (puncture f) (code (ap f ident)) :=
  .abs (.app (.refl _ _) (.app (.var _) (.abs (.erase not_sol_bot (by simp)))))

theorem mixedApprox (f) : Approx (mixed f) (top f) :=
  .app (.refl _ _) (.app (punctureApprox f) (.refl _ _))

theorem punctureRun (p : Closed f) : Red (ap (puncture f) ident) (ap f (lam bot)) := by
  refine (Red.beta _ _).trans ?_
  exact (runAux (s := push ident v) (k := 0) p (fun _ h => by omega) rfl).ap
    (Red.beta (v 0) (lam bot))

theorem mixedRun (p : Closed f) : H (mixed f) (ap f bot) := by
  have r := ((check (t := ap f ident) ⟨p,ci⟩).ap (punctureRun p)).trans (Red.beta (v 0) _)
  exact r.eqH.trans (.app (.refl _) absBot)

theorem topRun (p : Closed f) : Red (top f) (ap f ident) := executes ⟨p,ci⟩

theorem testSeparates (p : Closed f) :
    Sol (ap (code (ap f ident)) test) ∧ ¬ Sol (ap (puncture f) test) := by
  refine ⟨sol_ident.back (check ⟨p,ci⟩),fun z => ?_⟩
  have e := checkExact (t := ap f ident) ⟨p,ci⟩ (punctureApprox f) z
  cases e

/-- One fixed driver, one root contraction, and a change at one
    fixed address in its second copy suffice to test antisymmetry. -/
theorem criterion : AntisymmetricH ↔
    ∀ f, Closed f → Below (top f) (mixed f) → H (top f) (mixed f) := by
  constructor
  · intro h f _ p
    exact h _ _ p (Directed.below ⟨_,_,.refl _,.refl _,mixedApprox f⟩)
  intro h
  apply reverseCriterion.mpr
  intro f p q
  have l := (topRun p).eqH
  have r := mixedRun p
  exact l.symm.trans ((h f p ((Below.congr l r).mpr q)).trans r)

/-- Just the protection of these particular immediate reducts
    suffices, even though the sources admit no proper solvable pruning. -/
theorem protection : AntisymmetricH ↔ ∀ t, Closed t → Protected (result t) := by
  constructor
  · intro h t _ u e q
    exact h _ _ q (Directed.below ⟨_,_,.refl _,.refl _,e⟩)
  intro h
  exact criterion.mpr fun f p => h (ap f ident) ⟨p,ci⟩ (mixedApprox f)

theorem simplePrunings (p : Closed f) (s : Simple a)
    (q : Approx u (ap (source f) a)) (z : Sol u) :
    u = ap (source f) a ∨ Twin u (ap (source f) bot) := by
  cases q with
  | erase n _ => exact (n z).elim
  | app e d =>
    rw [rigid p e z.left]
    rcases s d with rfl|h
    · exact .inl rfl
    exact .inr (.app (.refl _ _) (.erase h (fun _ => not_sol_bot)))

theorem twoPrunings (p : Closed f) (q : Approx u (ap (source f) ident)) (z : Sol u) :
    u = ap (source f) ident ∨ Twin u (ap (source f) bot) :=
  simplePrunings p simpleI q z

theorem lowerPrunings (p : Closed f) (q : Approx u (ap (source f) bot)) (z : Sol u) :
    Twin u (ap (source f) bot) := by
  cases q with
  | erase n _ => exact (n z).elim
  | app e d =>
    rw [rigid p e z.left]
    exact .app (.refl _ _) (.erase (fun h => not_sol_bot (d.sol h)) (fun _ => not_sol_bot))

/-- The tested program has just one redex. Before contracting, the
    upper application has at most two solvable prunings up to Twin. -/
theorem simpleCriterion : AntisymmetricH ↔
    ∀ f, Closed f → Below (ap (source f) ident) (ap (source f) bot) →
      H (ap (source f) ident) (ap (source f) bot) := by
  constructor
  · intro h f _ l
    exact h _ _ l (.app (.refl _) (.least _))
  intro h
  apply reverseCriterion.mpr
  intro f p l
  have i := ((represents p).ap (Red.refl ident)).eqH
  have o := ((represents p).ap (Red.refl bot)).eqH
  exact i.symm.trans ((h f p ((Below.congr i o).mpr l)).trans o)

/-- Any failure has a witness with no third solvable pruning up to
    two-sided erasure. The statement includes open prunings. -/
theorem twoCriterion : AntisymmetricH ↔
    ∀ a b, Closed a → Closed b → Approx a b → Sol a → (¬ Twin a b) →
      (∀ u, Approx u b → Sol u → Twin u a ∨ u = b) → Below b a → H b a := by
  constructor
  · intro h a b _ _ i _ _ _ l
    exact h _ _ l (Directed.below ⟨_,_,.refl _,.refl _,i⟩)
  intro h
  apply simpleCriterion.mpr
  intro f p l
  by_cases d : H (ap (source f) ident) (ap (source f) bot)
  · exact d
  have z : Sol (ap (source f) bot) :=
    Classical.byContradiction fun n => d (.uns (fun e => n (belowSol l e)) n)
  exact h _ _ ⟨sourceClosed p,co⟩ ⟨sourceClosed p,ci⟩
    (.app (.refl _ _) (.erase not_sol_bot (by simp))) z (fun t => d t.eqH.symm)
    (fun _ q s => (twoPrunings p q s).symm) l

end RangeH.Marks.OneRedex
