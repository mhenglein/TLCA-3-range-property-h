import extension.TwoEventSpines

/- Every address of a variable leaf is a distinct letter. Substituting
   for that variable attaches its history to the argument's first leaf.
   Forgetting all leaves carrying a chosen letter simulates erasure at
   its source, even after the variable's binder has fired. -/
namespace RangeH.Marks.Clock.TwoEvent.Words
open Tm Frontier

abbrev Addr := List Bool
abbrev Word := List Addr

inductive Tree where
  | leaf (i : Nat) (w : Word)
  | abs (b : Tree)
  | app (f a : Tree)
open RangeH.Marks.Clock.TwoEvent.Words.Tree

def name (p : Addr) : Tm → Tree
  | v i => leaf i [p]
  | lam b => abs (name (false::p) b)
  | ap f x => app (name (false::p) f) (name (true::p) x)

def raw : Tree → Tm
  | leaf i _ => v i
  | abs b => lam (raw b)
  | app f x => ap (raw f) (raw x)

def erase (k : Addr) : Tree → Tm
  | leaf i w => if k ∈ w then bot else v i
  | abs b => lam (erase k b)
  | app f x => ap (erase k f) (erase k x)

def Full : Tree → Prop
  | leaf _ w => w ≠ []
  | abs b => Full b
  | app f x => Full f ∧ Full x

variable {t u b d x y f g : Tree} {i : Nat} {k p : Addr} {w : Word}
  {a m z l r : Tm}

theorem named (z p) : raw (name p z) = z ∧ Full (name p z) := by
  induction z generalizing p <;> simp_all [name,raw,Full]

theorem pruning (k t) : Approx (erase k t) (raw t) := by
  induction t with
  | leaf => rw [erase,raw]; split; exact blank _; exact .var _
  | abs _ i => exact .abs i
  | app _ _ i j => exact .app i j

def add (w : Word) : Tree → Tree
  | leaf i s => leaf i (w ++ s)
  | abs b => abs (add w b)
  | app f x => app (add w f) x

private theorem rawAdd (w t) : raw (add w t) = raw t := by
  induction t <;> simp_all [add,raw]

private theorem absent (n : k ∉ w) (t) : erase k (add w t) = erase k t := by
  induction t <;> simp_all [erase,add]

private theorem hit (h : k ∈ w) (t) : ¬ Sol (erase k (add w t)) := by
  induction t with
  | leaf => simpa [erase,add,h] using not_sol_bot
  | abs _ i => intro h; cases h with | under e => exact i e
  | app _ _ i _ => exact fun s => i s.left

def rename (r : Nat → Nat) : Tree → Tree
  | leaf i w => leaf (r i) w
  | abs b => abs (rename (inc r) b)
  | app f x => app (rename r f) (rename r x)

def lift (s : Nat → Tree) : Nat → Tree
  | 0 => leaf 0 []
  | i+1 => rename Nat.succ (s i)

def replace (s : Nat → Tree) : Tree → Tree
  | leaf i w => add w (s i)
  | abs b => abs (replace (lift s) b)
  | app f x => app (replace s f) (replace s x)

def plug (b x) := replace (fun i => Nat.casesOn i x (fun j => leaf j [])) b

private theorem rawRename (t r) : raw (rename r t) = ren r (raw t) := by
  induction t generalizing r <;> simp_all [rename,raw,ren]

private theorem eraseRename (t r k) : erase k (rename r t) = ren r (erase k t) := by
  induction t generalizing r with
  | leaf => rw [erase,rename,erase]; split; exact (co.weak _).symm; rfl
  | abs _ i => rw [erase,rename,erase,ren,i]
  | app _ _ i j => rw [erase,rename,erase,ren,i,j]

private theorem rawReplace (t s) : raw (replace s t) = sub (fun i => raw (s i)) (raw t) := by
  have aux (s : Nat → Tree) : (fun i => raw (lift s i)) = up (fun i => raw (s i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact rawRename _ _
  induction t generalizing s <;> simp_all [raw,replace,rawAdd,sub]

private theorem eraseReplace (t s k) :
    Twin (erase k (replace s t)) (sub (fun i => erase k (s i)) (erase k t)) := by
  have aux (s : Nat → Tree) : (fun i => erase k (lift s i)) = up (fun i => erase k (s i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact eraseRename _ _ _
  induction t generalizing s with
  | leaf i w =>
    rw [replace,erase]
    split
    · rename_i h
      rw [co.fixed]
      exact .erase (hit h _) (fun _ => not_sol_bot)
    · rename_i h
      rw [absent h,sub]
      exact .refl _ _
  | abs t i =>
    rw [replace,erase,erase,sub,← aux]
    exact .abs (i _)
  | app f x i j => exact .app (i _) (j _)

theorem rawPlug (b x) : raw (plug b x) = inst (raw b) (raw x) := by
  rw [plug,rawReplace,inst]
  congr 1
  funext i
  cases i <;> rfl

theorem erasePlug (b x k) :
    Twin (erase k (plug b x)) (inst (erase k b) (erase k x)) := by
  rw [plug,inst]
  refine (eraseReplace _ _ _).trans ?_
  have e : (fun i => erase k (Nat.casesOn i x (fun j => leaf j []))) = push (erase k x) v := by
    funext i; cases i <;> rfl
  rw [e]
  exact .refl _ _

private theorem keepAdd (p : Full t) (w) : Full (add w t) := by
  induction t with
  | leaf => simp_all [Full,add]
  | abs _ i => exact i p
  | app _ _ i _ => exact ⟨i p.1,p.2⟩

private theorem keepRename (p : Full t) (r) : Full (rename r t) := by
  induction t generalizing r <;> simp_all [Full,rename]

private theorem keepReplace (p : Full t) {s} (h : ∀ i, Full (s i) ∨ ∃ j, s i = leaf j []) :
    Full (replace s t) := by
  induction t generalizing s with
  | leaf i w =>
    rcases h i with d|⟨j,e⟩
    · exact keepAdd d _
    rw [replace,e,add,List.append_nil]
    exact p
  | abs _ i =>
    apply i p
    intro j
    cases j with
    | zero => exact .inr ⟨_,rfl⟩
    | succ j =>
      rcases h j with d|⟨u,e⟩
      · exact .inl (keepRename d _)
      exact .inr ⟨u+1,by rw [lift,e,rename]⟩
  | app _ _ i j => exact ⟨i p.1 h,j p.2 h⟩

private theorem keepPlug (p : Full b) (q : Full x) : Full (plug b x) := by
  apply keepReplace p
  intro i
  cases i with
  | zero => exact .inl q
  | succ => exact .inr ⟨_,rfl⟩

inductive Step : Tree → Tree → Prop where
  | atom (i : Nat) (w : Word) : Step (leaf i w) (leaf i w)
  | under {b d : Tree} : Step b d → Step (abs b) (abs d)
  | pair {f g x y : Tree} : Step f g → Step x y → Step (app f x) (app g y)
  | fire {b d x y : Tree} : Step b d → Step x y → Step (app (abs b) x) (plug d y)

inductive Trace : Tree → Tree → Prop where
  | nil (t : Tree) : Trace t t
  | next {t u v : Tree} : Step t u → Trace u v → Trace t v

private theorem congrArg₂ (f : Tm → Tm → Tm) {a b c d} (h : a = b) (k : c = d) : f a c = f b d := by
  rw [h,k]

private theorem liftPar (r : Par a z) (h : raw t = a) : ∃ u, Step t u ∧ raw u = z := by
  induction r generalizing t with
  | var =>
    cases t <;> simp [raw] at h
    subst_vars
    exact ⟨_,.atom _ _,rfl⟩
  | lam _ i =>
    cases t <;> simp [raw] at h
    obtain ⟨_,p,q⟩ := i h
    exact ⟨_,.under p,congrArg lam q⟩
  | ap _ _ i j =>
    cases t <;> simp [raw] at h
    obtain ⟨_,p,q⟩ := i h.1
    obtain ⟨_,r,s⟩ := j h.2
    exact ⟨_,.pair p r,congrArg₂ ap q s⟩
  | beta _ _ i j =>
    cases t <;> simp [raw] at h
    rename_i b x
    cases b <;> simp [raw] at h
    obtain ⟨_,p,q⟩ := i h.1
    obtain ⟨_,r,s⟩ := j h.2
    exact ⟨_,.fire p r,by rw [rawPlug,q,s]⟩

theorem label (r : Red a z) (h : raw t = a) : ∃ u, Trace t u ∧ raw u = z := by
  induction r generalizing t with
  | refl => exact ⟨_,.nil _,h⟩
  | step p _ i =>
    obtain ⟨_,e,q⟩ := liftPar p h
    obtain ⟨_,j,d⟩ := i q
    exact ⟨_,.next e j,d⟩

private theorem Step.full (r : Step t u) (h : Full t) : Full u := by
  induction r with
  | atom => exact h
  | under _ i => exact i h
  | pair _ _ i j => exact ⟨i h.1,j h.2⟩
  | fire _ _ i j => exact keepPlug (i h.1) (j h.2)

theorem Trace.full (r : Trace t u) (h : Full t) : Full u := by
  induction r with
  | nil => exact h
  | next p _ i => exact i (p.full h)

private theorem Step.plan (r : Step t u) :
    ∃ s : Selection, s.run (raw t) = raw u ∧ ∀ k, Twin (s.run (erase k t)) (erase k u) := by
  induction r with
  | atom => exact ⟨.skip,rfl,fun _ => .refl _ _⟩
  | under _ i =>
    obtain ⟨s,p,h⟩ := i
    exact ⟨.abs s,congrArg lam p,fun k => .abs (h k)⟩
  | pair _ _ i j =>
    obtain ⟨s,p,h⟩ := i
    obtain ⟨r,q,d⟩ := j
    exact ⟨.app s r,congrArg₂ ap p q,fun k => .app (h k) (d k)⟩
  | fire _ _ i j =>
    obtain ⟨s,p,h⟩ := i
    obtain ⟨r,q,d⟩ := j
    refine ⟨.beta s r,?_,?_⟩
    · rw [rawPlug]
      exact congrArg₂ inst p q
    intro k
    exact Twin.trans ((h k).plug (d k)) (erasePlug _ _ _).flip

/-- One fixed plan works simultaneously for every letter. -/
theorem Trace.plan (r : Trace t u) :
    ∃ ss, runPlan ss (raw t) = raw u ∧ ∀ k, Twin (runPlan ss (erase k t)) (erase k u) := by
  induction r with
  | nil => exact ⟨[],rfl,fun _ => .refl _ _⟩
  | next p _ i =>
    obtain ⟨s,e,h⟩ := p.plan
    obtain ⟨ss,d,g⟩ := i
    refine ⟨s::ss,by rw [runPlan,e,d],?_⟩
    intro k
    exact (reciprocal (planApprox ss (forgetTwin (h k)))
      (planApprox ss (forgetTwin (h k).flip))).trans (g k)

/-- Each position is read from root to leaf. The initial letter
    naming a position is the reverse path. -/
inductive At : Tree → Addr → Word → Prop where
  | here (i : Nat) (w : Word) : At (leaf i w) [] w
  | under {t : Tree} {p : Addr} {w : Word} : At t p w → At (abs t) (false::p) w
  | left {t u : Tree} {p : Addr} {w : Word} : At t p w → At (app t u) (false::p) w
  | right {t u : Tree} {p : Addr} {w : Word} : At u p w → At (app t u) (true::p) w

inductive Live : Tm → Addr → Prop where
  | here (i : Nat) : Live (v i) []
  | under {t : Tm} {p : Addr} : Live t p → Live (lam t) (false::p)
  | left {t u : Tm} {p : Addr} : Sol (ap t u) → Live t p → Live (ap t u) (false::p)
  | right {t u : Tm} {p : Addr} : Sol (ap t u) → Live u p → Live (ap t u) (true::p)

def Uses (z : Tm) (t : Tree) (k : Addr) := ∃ p w, Live z p ∧ At t p w ∧ k ∈ w

theorem At.named (h : At (name k z) p w) : w = [p.reverse ++ k] := by
  induction z generalizing k p with
  | v => rw [name] at h; cases h; rfl
  | lam _ i =>
    rw [name] at h
    cases h with | under e => simpa using i e
  | ap _ _ i j =>
    rw [name] at h
    cases h with
    | left e => simpa using i e
    | right e => simpa using j e

theorem Live.sol (h : Live z p) : Sol z := by
  induction h with
  | here => exact .var _ _
  | under _ i => exact .under i
  | left e | right e => exact e

theorem Live.mono (h : Live z p) (q : Approx z l) : Live l p := by
  have s := h.sol
  induction h generalizing l with
  | here =>
    cases q with
    | erase d => exact (d s).elim
    | var => exact .here _
  | under h i =>
    cases q with
    | erase d => exact (d s).elim
    | abs q => exact .under (i q h.sol)
  | left e h i =>
    have a := q.sol e
    cases q with
    | erase d => exact (d s).elim
    | app q _ => exact .left a (i q h.sol)
  | right e h i =>
    have a := q.sol e
    cases q with
    | erase d => exact (d s).elim
    | app _ q => exact .right a (i q h.sol)

private theorem anyLive (h : Sol z) : ∃ p, Live z p := by
  induction z with
  | v => exact ⟨_,.here _⟩
  | lam _ i =>
    cases h with | under h =>
    obtain ⟨_,e⟩ := i h
    exact ⟨_,.under e⟩
  | ap _ _ i _ =>
    obtain ⟨_,e⟩ := i h.left
    exact ⟨_,.left h e⟩

private theorem extra (h : Approx a z) (n : ¬ Twin a z) : ∃ p, Live z p ∧ ¬ Live a p := by
  have s : Sol z := Classical.byContradiction fun d =>
    n (.erase (fun k => d (h.sol k)) (fun _ => d))
  induction h with
  | var => exact (n (.var _)).elim
  | erase d =>
    obtain ⟨_,h⟩ := anyLive s
    exact ⟨_,h,fun q => d q.sol⟩
  | abs _ i =>
    cases s with | under s =>
    obtain ⟨_,h,d⟩ := i (fun k => n (.abs k)) s
    exact ⟨_,.under h,by intro q; cases q with | under q => exact d q⟩
  | @app f g x y e r i j =>
    by_cases k : Twin f g
    · have live : Sol y := Classical.byContradiction fun d =>
        n (.app k (.erase (fun q => d (r.sol q)) (fun _ => d)))
      obtain ⟨_,h,d⟩ := j (fun q => n (.app k q)) live
      exact ⟨_,.right s h,by intro q; cases q with | right _ q => exact d q⟩
    obtain ⟨_,h,d⟩ := i k s.left
    exact ⟨_,.left s h,by intro q; cases q with | left _ q => exact d q⟩

theorem read (h : Full t) (e : Live (raw t) p) : ∃ w, At t p w ∧ w ≠ [] := by
  induction t generalizing p with
  | leaf => rw [raw] at e; cases e; exact ⟨_,.here _ _,h⟩
  | abs _ i =>
    rw [raw] at e
    cases e with | under e =>
    obtain ⟨_,q,n⟩ := i h e
    exact ⟨_,.under q,n⟩
  | app _ _ i j =>
    rw [raw] at e
    cases e with
    | left _ e =>
      obtain ⟨_,q,n⟩ := i h.1 e
      exact ⟨_,.left q,n⟩
    | right _ e =>
      obtain ⟨_,q,n⟩ := j h.2 e
      exact ⟨_,.right q,n⟩

private theorem At.kill (e : At t p w) (j : k ∈ w) : ¬ Live (erase k t) p := by
  induction e with
  | here =>
    rw [erase,if_pos j]
    exact fun h => not_sol_bot h.sol
  | under _ i => rw [erase]; intro h; cases h with | under h => exact i j h
  | left _ i => rw [erase]; intro h; cases h with | left _ h => exact i j h
  | right _ i => rw [erase]; intro h; cases h with | right _ h => exact i j h

theorem Uses.blocks (e : Uses z t k) : ¬ Approx z (erase k t) := by
  obtain ⟨_,_,l,q,d⟩ := e
  exact fun h => q.kill d (l.mono h)

private theorem spare (e : Approx z (raw t)) (h : ¬ Uses z t k) : Approx z (erase k t) := by
  induction t generalizing z with
  | leaf i w =>
    rw [raw] at e
    rw [erase]
    split
    · rename_i j
      cases e with
      | erase d => exact .erase d (by simp)
      | var => exact (h ⟨_,_,.here _,.here _ _,j⟩).elim
    exact e
  | abs _ i =>
    rw [raw] at e
    cases e with
    | erase d => exact .erase d (by simp)
    | abs e =>
      refine .abs (i e ?_)
      rintro ⟨_,_,a,b,c⟩
      exact h ⟨_,_,.under a,.under b,c⟩
  | app _ _ i j =>
    by_cases s : Sol z
    · rw [raw] at e
      cases e with
      | erase d => exact (d s).elim
      | app e g =>
        refine .app (i e ?_) (j g ?_)
        · rintro ⟨_,_,a,b,c⟩
          exact h ⟨_,_,.left s a,.left b,c⟩
        · rintro ⟨_,_,a,b,c⟩
          exact h ⟨_,_,.right s a,.right b,c⟩
    exact .erase s (by simp)

/-- Reading only the leaves still live in a structural pruning detects
    exactly whether erasing a letter would destroy that pruning. -/
theorem usesIff (e : Approx z (raw t)) : Uses z t k ↔ ¬ Approx z (erase k t) :=
  ⟨Uses.blocks,fun h => Classical.byContradiction fun d => h (spare e d)⟩

def Minimal (x : Tm) :=
  ∀ ⦃a⦄, Approx a x → Below x a → Twin a x

def Strict (x y : Tm) := Approx x y ∧ Below y x ∧ ¬ H x y

theorem Strict.minimize (h : Strict a z) :
    ∃ x y, Strict x y ∧ Minimal x ∧ Approx x a ∧ (y = a ∨ y = z) := by
  suffices aux : ∀ n u, Approx u a → Below a u → liveSize u ≤ n →
      ∃ x, Minimal x ∧ Approx x a ∧ Below a x by
    obtain ⟨x,m,l,r⟩ := aux _ a (.refl _ _) (.refl _) (Nat.le_refl _)
    by_cases e : H x a
    · exact ⟨x,z,⟨approxTrans l h.1,h.2.1.trans r,fun g => h.2.2 (e.symm.trans g)⟩,m,l,.inr rfl⟩
    exact ⟨x,a,⟨l,r,e⟩,m,l,.inl rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u p q l
    by_cases m : Minimal u
    · exact ⟨_,m,p,q⟩
    apply Classical.byContradiction
    intro d
    apply m
    intro x e i
    rcases liveCompare e with lt|⟨_,s⟩
    · exact (d (ih _ (Nat.lt_of_lt_of_le lt l) _ (approxTrans e p)
        (q.trans i) (Nat.le_refl _))).elim
    exact s

theorem strictPair (forward : Bool) (failure : ¬ FixedOperator.Test forward) :
    ∃ x y, Strict x y ∧ Minimal x := by
  obtain ⟨x,y,t,h,_⟩ := Minimum.existsLeast 0
    (fun p => failure ((FixedOperator.criterion forward).mp p))
  have p : Strict x y := ⟨h.first,
    (Directed.below ⟨_,_,.refl _,.refl _,h.last⟩).trans (.eq h.equal.symm),h.different⟩
  obtain ⟨_,_,e,k,_⟩ := p.minimize
  exact ⟨_,_,e,k⟩

/-- Every live source letter is read on *any* pruning of the target
    that still dominates the source in the comparison preorder. -/
theorem covers (h : Minimal (raw t)) (r : Trace t u) (e : Approx z (raw u))
    (b : Below (raw t) z) : Uses z u k ↔ Uses (raw t) t k := by
  obtain ⟨ss,p,w⟩ := r.plan
  constructor
  · intro d
    apply Classical.byContradiction
    intro n
    have j := planApprox ss (spare (.refl _ _) n)
    rw [p] at j
    exact d.blocks (approxTrans e (approxTrans j (forgetTwin (w k))))
  intro d
  apply Classical.byContradiction
  intro n
  have g := approxTrans (spare e n) (forgetTwin (w k).flip)
  have i : Below z (erase k t) := Directed.below ⟨_,_,.refl _,planRed ss _,g⟩
  exact d.blocks (forgetTwin (h (pruning _ _) (b.trans i)).flip)

/-- The forward implication of the preceding lemma needs neither
    minimality nor a return comparison. -/
theorem fromSource (r : Trace t u) (e : Uses (raw u) u k) : Uses (raw t) t k := by
  obtain ⟨ss,p,w⟩ := r.plan
  apply Classical.byContradiction
  intro n
  have j := planApprox ss (spare (.refl _ _) n)
  rw [p] at j
  exact e.blocks (approxTrans j (forgetTwin (w k)))

/-- Every letter at every extra leaf also appears at a different
    leaf, one retained in the lower pruning. -/
theorem repeats (h : Minimal (raw t)) (r : Trace t u) (e : Approx z (raw u))
    (b : Below (raw t) z) (l : Live (raw u) p) (d : ¬ Live z p)
    (s : At u p w) (j : k ∈ w) :
    ∃ q v, q ≠ p ∧ Live z q ∧ At u q v ∧ k ∈ v := by
  have a := fromSource r (k := k) ⟨p,w,l,s,j⟩
  obtain ⟨q,v,g,i,c⟩ := (covers h r e b).mpr a
  exact ⟨q,v,fun eq => d (eq ▸ g),g,i,c⟩

/-- A forward structural pair x ⊑₀ y with a strict reverse
    certificate. Pull the latter's left reduction back to x.
    Every tracing of its right reduction then has two proper layers
    of growth, reusing only letters already present in the bottom. -/
theorem twoLayers (h : Strict a m) (n : Minimal a)
    (q : Red m z) (r : Trace (name [] a) u) (j : Approx z (raw u)) :
    ∃ v, Red a v ∧ Approx v z ∧
      (∃ p w, Live z p ∧ ¬ Live v p ∧ At u p w ∧ w ≠ []) ∧
      (∃ p w, Live (raw u) p ∧ ¬ Live z p ∧ At u p w ∧ w ≠ []) ∧
      (∀ p w k, Live (raw u) p → (¬ Live v p) → At u p w → k ∈ w →
        ∃ s d, s ≠ p ∧ Live v s ∧ At u s d ∧ k ∈ d) := by
  obtain ⟨v,p,i⟩ := followRight h.1 q
  obtain ⟨ss,b,_⟩ := r.plan
  rw [(named _ _).1] at b
  have eq : H a (raw u) := b ▸ (planRed ss a).eqH
  have f := r.full (named _ _).2
  obtain ⟨l,g,y⟩ := extra i (fun d => h.2.2 (p.eqH.trans (d.eqH.trans q.eqH.symm)))
  obtain ⟨w,c,o⟩ := read f (g.mono j)
  obtain ⟨k,s,d⟩ := extra j (fun d => h.2.2 (eq.trans (d.eqH.symm.trans q.eqH.symm)))
  obtain ⟨w',c',o'⟩ := read f s
  refine ⟨v,p,i,⟨l,w,g,y,c,o⟩,⟨k,w',s,d,c',o'⟩,?_⟩
  intro l w k
  have n' : Minimal (raw (name [] a)) := by rw [(named _ _).1]; exact n
  have d' : Below (raw (name [] a)) v := by rw [(named _ _).1]; exact .eq p.eqH
  exact repeats (p := l) (w := w) (k := k) n' r (approxTrans i j) d'

/-- Minimize over the entire family of terms with a distinct
    mutually comparable partner. This is stronger than Minimal. -/
def Smallest (x : Tm) := Tied x ∧ ∀ y, Tied y → Minimum.mass 0 x ≤ Minimum.mass 0 y

theorem smallest (forward : Bool) (failure : ¬ FixedOperator.Test forward) :
    ∃ x, Smallest x ∧ Minimum.Rises 0 x := by
  obtain ⟨x,y,⟨i,p,d⟩,_⟩ := strictPair forward failure
  have h : Tied x := ⟨y,Directed.below ⟨_,_,.refl _,.refl _,i⟩,p,d⟩
  obtain ⟨_,w,k,s⟩ := Minimum.chooseRising 0 Tied h (fun _ _ e r => e.congr r.eqH)
  exact ⟨_,⟨w,k⟩,s⟩

private theorem Smallest.proper (h : Smallest a) (i : Approx z a) (d : ¬ Twin z a) :
    ¬ Tied z := by
  intro e
  exact Nat.not_lt_of_ge (h.2 _ e) ((Minimum.compareMass 0 i).resolve_right (fun k => d k.2))

theorem Smallest.minimal (h : Smallest a) : Minimal a := by
  intro z i b
  apply Classical.byContradiction
  intro d
  apply h.proper i d
  by_cases q : H z a
  · exact h.1.congr q.symm
  exact ⟨a,Directed.below ⟨_,_,.refl _,.refl _,i⟩,b,q⟩

theorem Trace.eqH (p : Trace t u) : H (raw t) (raw u) := by
  obtain ⟨ss,h,_⟩ := p.plan
  exact h ▸ (planRed ss _).eqH

theorem Trace.deleted (p : Trace t u) (k) : H (erase k t) (erase k u) := by
  obtain ⟨ss,_,h⟩ := p.plan
  exact (planRed ss _).eqH.trans (h k).eqH

/-- Track a letter in both arms of a fork from a smallest source.
    Either the right word contains it at a retained leaf where the
    left deletion still leaves that leaf live, or intersecting the
    right deletion with the actual middle gives the deleted class. -/
theorem letterTest (h : Smallest (raw t)) (p : Trace t x) (q : Trace t y)
    (l : Approx (raw x) z) (r : Approx z (raw y)) (d : Uses (raw t) t k)
    (j : Common z (erase k y) m) :
    (∃ s w, Live (erase k x) s ∧ At y s w ∧ k ∈ w) ∨ H m (erase k t) := by
  by_cases diff : Uses (erase k x) y k
  · exact .inl diff
  have i := approxTrans (pruning k x) l
  have b := spare (approxTrans i r) diff
  have a := jointLower i b j.2.2
  have low : Below (erase k t) m :=
    Directed.below ⟨_,_,.refl _,.refl _,a⟩ |> (Below.eq (p.deleted k)).trans
  have high : Below m (erase k t) :=
    (Directed.below ⟨_,_,.refl _,.refl _,j.2.1⟩).trans (.eq (q.deleted k).symm)
  exact .inr (Classical.byContradiction fun e => h.proper (pruning k t)
    (fun g => d.blocks (forgetTwin g.flip)) ⟨m,low,high,fun u => e u.symm⟩)

/-- Every strict sandwich from a smallest source has both the
    repeated-letter obstruction and the one-letter deletion test. -/
theorem fork (h : Smallest (raw t)) (p : Trace t x) (q : Trace t y)
    (l : Approx (raw x) z) (r : Approx z (raw y)) (d : ¬ H (raw t) z) (f : Full t) :
    (∃ s w, Live z s ∧ ¬ Live (raw x) s ∧ At y s w ∧ w ≠ []) ∧
    (∃ s w, Live (raw y) s ∧ ¬ Live z s ∧ At y s w ∧ w ≠ []) ∧
    (∀ s w k, Live (raw y) s → (¬ Live (raw x) s) → At y s w → k ∈ w →
      ∃ b u, b ≠ s ∧ Live (raw x) b ∧ At y b u ∧ k ∈ u) ∧
    ∀ k m, Uses (raw t) t k → Common z (erase k y) m → (¬ H m (erase k t)) →
      ∃ s w, Live (erase k x) s ∧ At y s w ∧ k ∈ w := by
  obtain ⟨a,i,j⟩ := extra l (fun k => d (p.eqH.trans k.eqH))
  obtain ⟨w,e,n⟩ := read (q.full f) (i.mono r)
  obtain ⟨b,g,c⟩ := extra r (fun k => d (q.eqH.trans k.eqH.symm))
  obtain ⟨v,m,u⟩ := read (q.full f) g
  exact ⟨⟨a,w,i,j,e,n⟩,⟨b,v,g,c,m,u⟩,
    fun _ _ _ => repeats h.minimal q (approxTrans l r) (.eq p.eqH),
    fun _ _ s t => (letterTest h p q l r s t).resolve_right⟩

end RangeH.Marks.Clock.TwoEvent.Words
