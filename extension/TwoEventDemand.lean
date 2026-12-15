import extension.TwoEventBody

/- In the diagonal case the two slices differ by replacing some
   occurrences of a single free variable by I. Keep those occurrences
   distinct from the others through beta reduction and enlargement. -/
namespace RangeH.Marks.Clock.TwoEvent
open Tm Frontier

/-- The second and third entries replace exactly the marked occurrences
    of variable k by I and Ω respectively. -/
inductive Marked : Nat → Tm → Tm → Tm → Prop where
  | var (k i) : Marked k (v i) (v i) (v i)
  | spot (k) : Marked k (v k) ident bot
  | app {k x y z a b c} : Marked k x y z → Marked k a b c →
      Marked k (ap x a) (ap y b) (ap z c)
  | abs {k x y z} : Marked (k+1) x y z → Marked k (lam x) (lam y) (lam z)

variable {x y z a b c t u f g w : Tm} {k j n : Nat} {r : Nat → Nat} {s : Env}
  {xs ys zs : List Tm}

theorem Marked.same (k t) : Marked k t t t := by
  induction t generalizing k with
  | v => exact .var _ _
  | ap _ _ i j => exact .app (i _) (j _)
  | lam _ i => exact .abs (i _)

theorem Marked.opened (m : Marked k x y z) (d : s k = ident) :
    sub s x = sub s y := by
  induction m generalizing s with
  | var => rfl
  | spot => rw [sub,d,ci.fixed]
  | app _ _ i j => rw [sub,sub,i d,j d]
  | @abs k _ _ _ _ i =>
    have e : up s (k+1) = ident := by
      change wk (s k) = _
      rw [d]; rfl
    rw [sub,sub,i e]

theorem Marked.rename (m : Marked k x y z) (h : r k = j) :
    Marked j (ren r x) (ren r y) (ren r z) := by
  induction m generalizing r j with
  | var => exact .var _ _
  | spot =>
    rw [ren,h,ci.weak,co.weak]
    exact .spot _
  | app _ _ i l => exact .app (i h) (l h)
  | abs _ i => exact .abs (i (r := inc r) (congrArg Nat.succ h))

theorem Marked.subst {p q : Env} (m : Marked k x y z) (d : s k = v j)
    (e : ∀ i, Marked j (s i) (p i) (q i)) :
    Marked j (sub s x) (sub p y) (sub q z) := by
  induction m generalizing s p q j with
  | var _ i => exact e i
  | spot =>
    rw [sub,d,ci.fixed,co.fixed]
    exact .spot _
  | app _ _ i l => exact .app (i d e) (l d e)
  | @abs k _ _ _ _ i =>
    apply Marked.abs
    apply i (s := up s) (p := up p) (q := up q)
    · change wk (s k) = _
      rw [d]; rfl
    intro r
    cases r with
    | zero => exact .var _ _
    | succ r => exact (e r).rename (r := Nat.succ) rfl

theorem Marked.plug (m : Marked (k+1) x y z) (h : Marked k a b c) :
    Marked k (inst x a) (inst y b) (inst z c) := by
  apply m.subst (s := push a v) (p := push b v) (q := push c v) rfl
  intro i
  cases i with
  | zero => exact h
  | succ => exact .var _ _

theorem Marked.parallel (m : Marked k x y z) (p : Par x t) :
    ∃ u w, Par y u ∧ Par z w ∧ Marked k t u w := by
  induction p generalizing k y z with
  | var => exact ⟨_,_,.refl _,.refl _,m⟩
  | lam _ i =>
    cases m with | abs m =>
    obtain ⟨_,_,l,r,f⟩ := i m
    exact ⟨_,_,.lam l,.lam r,.abs f⟩
  | ap _ _ i j =>
    cases m with | app a b =>
    obtain ⟨_,_,l,r,f⟩ := i a
    obtain ⟨_,_,p,q,t⟩ := j b
    exact ⟨_,_,.ap l p,.ap r q,.app f t⟩
  | beta _ _ i j =>
    cases m with | app a b =>
    cases a with | abs a =>
    obtain ⟨_,_,l,r,f⟩ := i a
    obtain ⟨_,_,p,q,t⟩ := j b
    exact ⟨_,_,.beta l p,.beta r q,f.plug t⟩

theorem Marked.reduce (m : Marked k x y z) (p : Red x t) :
    ∃ u w, Red y u ∧ Red z w ∧ Marked k t u w := by
  induction p generalizing y z with
  | refl => exact ⟨_,_,.refl _,.refl _,m⟩
  | step p _ i =>
    obtain ⟨_,_,l,r,f⟩ := m.parallel p
    obtain ⟨_,_,a,b,t⟩ := i f
    exact ⟨_,_,.step l a,.step r b,t⟩

theorem Marked.erase (m : Marked k x y z) : Approx z x := by
  induction m with
  | var => exact .var _
  | spot => exact .erase not_sol_bot (by simp)
  | app _ _ i j => exact .app i j
  | abs _ i => exact .abs i

private theorem Marked.pullEval (e : Eval y ys) (m : Marked k x y z)
    (a : Stack (fun x y => ∃ z, Marked k x y z) xs ys) : Eval x xs := by
  induction e generalizing k x z xs with
  | var => cases m; exact .var _ _
  | app _ i =>
    cases m with | app f h => exact .app (i f (.cons ⟨_,h⟩ a))
  | pop _ i =>
    cases m with
    | spot => exact .var _ _
    | abs m =>
      cases a with | cons h t =>
      obtain ⟨_,g⟩ := h
      exact .pop (i (m.plug g) t)
  | under _ i =>
    cases a
    cases m with
    | spot => exact .var _ _
    | abs m => exact .under (i m .nil)

theorem Marked.pull (m : Marked k x y z) (live : Sol y) : Sol x :=
  m.pullEval live .nil

/-- Move the marked occurrences across a structural comparison.
    A discarded source needs no marks in the new subtree. -/
theorem Marked.transfer (m : Marked k x y z) (p : Approx x t) :
    ∃ u w, Marked k t u w ∧ Approx y u ∧ Joint y w z := by
  induction m generalizing t with
  | var =>
    cases p with
    | var => exact ⟨_,_,.var _ _,.var _,.var _⟩
    | erase e _ => exact (e (.var _ _)).elim
  | spot =>
    cases p with
    | var => exact ⟨_,_,.spot _,.refl _ _,.right not_sol_bot⟩
    | erase e _ => exact (e (.var _ _)).elim
  | @app k x y z a b c m h i j =>
    cases p with
    | app p q =>
      obtain ⟨_,_,w,l,f⟩ := i p
      obtain ⟨_,_,v,r,g⟩ := j q
      exact ⟨_,_,.app w v,.app l r,.app f g⟩
    | erase e _ =>
      have no : ¬ Sol (ap y b) := fun live => e ((m.app h).pull live)
      exact ⟨_,_,.same _ _,.erase no (by simp),.left no⟩
  | @abs k x y z m i =>
    cases p with
    | abs p =>
      obtain ⟨_,_,w,l,f⟩ := i p
      exact ⟨_,_,.abs w,.abs l,.abs f⟩
    | erase e _ =>
      have no : ¬ Sol (lam y) := fun live => e (m.abs.pull live)
      exact ⟨_,_,.same _ _,.erase no (by simp),.left no⟩

/-- The marked open term is below the same term with I inserted. -/
def Admits (k : Nat) (x z : Tm) := ∃ y, Marked k x y z ∧ Below x y

private theorem jointBack (h : Approx z x) : Joint x z z := by
  induction h with
  | var => exact .var _
  | abs _ i => exact .abs i
  | app _ _ i j => exact .app i j
  | erase u _ => exact .right u

private theorem jointStack (h : Stack (Admits k) xs zs) (s : Env) :
    Stacks (xs.map (sub s)) (zs.map (sub s)) (zs.map (sub s)) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    obtain ⟨_,m,_⟩ := h
    exact .cons (jointBack (m.erase.mapSub (fun _ => .refl _ _))) ih

private theorem countedEval (h : EvalN x xs n) : Eval x xs := by
  induction h with
  | var => exact .var _ _
  | app _ i => exact .app i
  | pop _ i => exact .pop i
  | under _ i => exact .under i

private theorem stackSol : Eval x xs ↔ Sol (spine x xs) := by
  induction xs generalizing x with
  | nil => exact Iff.rfl
  | cons a xs i =>
    rw [spine_cons,← i]
    exact ⟨fun h => .app h,fun h => by cases h; assumption⟩

private theorem cut (p : Red (ap f a) t) (h : EvalN (sub s (ap f a)) xs n) :
    (∃ g b, t = ap g b ∧ Red f g ∧ Red a b) ∨
    ∃ m, m < n ∧ EvalN (sub s t) xs m := by
  rcases Guard.splitApp p with parts | ⟨b,q,r⟩
  · exact .inl parts
  obtain ⟨_,le,e⟩ := h.red ((q.apL (c := a)).mapSub (fun _ => .refl _))
  rw [sub,sub] at e
  cases e with | app e =>
  cases e with | pop e =>
  have d := r.mapSub (s := s) (fun _ => Red.refl _)
  rw [sub_inst] at d
  obtain ⟨_,_,w⟩ := e.red d
  exact .inr ⟨_,by omega,w⟩

/-- A comparison certificate x → t ⊑ u ← y yields two new marked
    problems, one on each reduct. Either can be used for descent.
    In the second case agreement of the two successful computations
    is needed only on their jointly demanded part. -/
theorem Marked.advance (m : Marked k x y z) (d : s k = ident)
    (p : Red x t) (q : Red y u) (i : Approx t u)
    (h : Eval (sub s x) (xs.map (sub s))) (l : Stack (Admits k) xs zs) :
    (∃ a, Admits k t a ∧ (Eval (sub s a) (zs.map (sub s)) → Eval (sub s z) (zs.map (sub s)))) ∧
    (∃ b, Admits k u b ∧ (Eval (sub s b) (zs.map (sub s)) → Eval (sub s z) (zs.map (sub s)))) := by
  obtain ⟨y',z',e,f,g⟩ := m.reduce p
  obtain ⟨v,w,o,j,b⟩ := g.transfer i
  have le : Below t y' := Directed.below ⟨_,_,.refl _,.refl _,i⟩ |>.trans
    (.eq (q.eqH.symm.trans e.eqH))
  have ge : Below u v := (Below.eq (q.eqH.symm.trans e.eqH)).trans
    (Directed.below ⟨_,_,.refl _,.refl _,j⟩)
  have back (h' : Eval (sub s z') (zs.map (sub s))) : Eval (sub s z) (zs.map (sub s)) := by
    have r := (f.mapSub (s := s) (fun _ => Red.refl _)).spineArg (zs.map (sub s))
    exact stackSol.mpr ((stackSol.mp h').back r)
  refine ⟨⟨_,⟨_,g,le⟩,back⟩,⟨_,⟨_,o,ge⟩,fun live => back ?_⟩⟩
  have u' : Eval (sub s y') (xs.map (sub s)) := by
    rw [← g.opened d]
    exact stackSol.mpr ((stackSol.mp h).fwd ((p.mapSub (fun _ => .refl _)).spineArg _))
  exact (b.substAll (r := s) (s := s) (t := s) (fun _ => .same _)).run (jointStack l s) u' live

private theorem comparisonPlug (l : Below x y) (r : Below a b) :
    Below (inst x a) (inst y b) :=
  (Below.eq (H.beta _ _).symm).trans (((Below.abs l).app r).trans (.eq (H.beta _ _)))

/-- With I supplied at the distinguished index, the marked occurrences
    may be erased without losing head convergence. All stack entries
    can have their own comparison certificates. -/
theorem Admits.run (m : Admits k x z) (l : Stack (Admits k) xs zs)
    (d : s k = ident) (fresh : ∀ i, s i = ident ∨ ∃ j, s i = v j)
    (h : EvalN (sub s x) (xs.map (sub s)) n) :
    Eval (sub s z) (zs.map (sub s)) := by
  induction n using Nat.strongRecOn generalizing k s x z xs zs with
  | ind n ih =>
    obtain ⟨y,m,e⟩ := m
    cases m with
    | var k i =>
      rw [sub] at h ⊢
      rcases fresh i with r | ⟨j,r⟩
      · rw [r] at h ⊢
        cases l with
        | nil => exact sol_ident
        | cons g a =>
          cases h with | pop h =>
          exact .pop (ih _ (by omega) g a d fresh h)
      rw [r]
      exact .var _ _
    | spot =>
      have w := (comparableIdentity e (.var _ _)).mpr (.refl _)
      cases Rule.variableFixed w
    | @abs k x y z m =>
      rw [sub] at h ⊢
      have u := bodyBelow e
      cases l with
      | nil =>
        cases h with | under h =>
        refine .under (ih _ (by omega) (k := k+1) ⟨_,m,u⟩ .nil ?_ ?_ h)
        · change wk (s k) = ident
          rw [d]; rfl
        intro i
        cases i with
        | zero => exact .inr ⟨_,rfl⟩
        | succ i =>
          change wk (s i) = _ ∨ _
          rcases fresh i with p|⟨j,p⟩
          · exact .inl (by rw [p]; rfl)
          exact .inr ⟨j+1,by change wk (s i) = _; rw [p]; rfl⟩
      | @cons a c xs zs g t =>
        obtain ⟨_,f,r⟩ := g
        cases h with | pop h =>
        rw [← sub_inst] at h
        apply Eval.pop
        rw [← sub_inst]
        exact ih _ (by omega) ⟨_,m.plug f,comparisonPlug u r⟩ t d fresh h
    | @app k x y z a b c f g =>
      have openEq := (f.app g).opened d
      obtain ⟨t,u,p,q,i⟩ := e.directed
      obtain ⟨⟨_,m₁,b₁⟩,⟨_,m₂,b₂⟩⟩ :=
        (f.app g).advance d p q i (countedEval h) l
      rcases cut p h with ⟨_,_,rfl,v,w⟩|⟨_,lt,r⟩
      · rcases cut q (openEq ▸ h) with ⟨_,_,rfl,v',w'⟩|⟨_,lt,r⟩
        · cases i with
          | erase dead _ => exact (dead ((Sol.pull (countedEval h).sol).fwd p)).elim
          | app r t =>
            cases h with | app h =>
            have ef : Below x y := Directed.below ⟨_,_,v,v',r⟩
            have eg : Below a b := Directed.below ⟨_,_,w,w',t⟩
            exact .app (ih _ (by omega) ⟨_,f,ef⟩ (.cons ⟨_,g,eg⟩ l) d fresh h)
        exact b₂ (ih _ lt m₂ l d fresh r)
      exact b₁ (ih _ lt m₁ l d fresh r)

theorem Admits.erase (m : Admits 0 x z) (h : Sol (inst x ident)) : Sol (inst z ident) := by
  obtain ⟨_,e⟩ := h.toN
  apply m.run (s := push ident v) (xs := []) (zs := []) .nil rfl _ e
  intro i
  cases i with
  | zero => exact .inl rfl
  | succ => exact .inr ⟨_,rfl⟩

private theorem simultaneous {p q : Env} (w : Tm)
    (e : ∀ i, Marked k (s i) (p i) (q i)) :
    Marked k (sub s w) (sub p w) (sub q w) := by
  induction w generalizing k s p q with
  | v i => exact e i
  | ap _ _ i j => exact .app (i e) (j e)
  | lam _ i =>
    apply Marked.abs
    apply i (s := up s) (p := up p) (q := up q)
    intro n
    cases n with
    | zero => exact .var _ _
    | succ n => exact (e n).rename (r := Nat.succ) rfl

/-- W(u,u) below W(I,u) implies that W(I,I) cannot need the first
    argument for head convergence. The other direction is monotonicity. -/
theorem diagonalDemand (e : Below (inst w (v 0)) (right w)) :
    Sol (inst (right w) ident) ↔ Sol (sub (push ident (push bot v)) w) := by
  let z := sub (up (push bot v)) w
  have m : Marked 0 (inst w (v 0)) (right w) z := by
    apply simultaneous
    intro i
    cases i with
    | zero => exact .var _ _
    | succ i =>
      cases i with
      | zero => exact .spot _
      | succ => exact .var _ _
  have d := diagonal (w := w) (.inr rfl : Input (v 0))
  have t : inst z ident = sub (push ident (push bot v)) w := inst_up _ _ _
  rw [← d,← t]
  exact ⟨Admits.erase ⟨_,m,e⟩,(m.erase.plug (.refl _ _)).sol⟩

/-- The same equivalence holds after applying an arbitrary observer,
    which can duplicate its input. -/
theorem observe (f : Tm) (e : Below (inst w (v 0)) (right w)) :
    Sol (ap f (inst (right w) ident)) ↔ Sol (ap f (sub (push ident (push bot v)) w)) := by
  have p : Below (inst (ap (wk (wk f)) w) (v 0)) (right (ap (wk (wk f)) w)) := by
    change Below (ap (inst (wk (wk f)) _) _) (ap (sub (up (push ident v)) (wk (wk f))) _)
    rw [inst_wk,sub_wk,show sub (push ident v) (wk f) = f from inst_wk _ _]
    exact .app (.refl _) e
  have h := diagonalDemand p
  have reduce (t : Tm) : sub (push ident (push t v)) (wk (wk f)) = f := by
    rw [← inst_up,sub_wk,inst_wk]
    exact inst_wk _ _
  rw [right,inst_up,sub,sub,reduce,reduce] at h
  simpa only [right,inst_up] using h

end RangeH.Marks.Clock.TwoEvent
