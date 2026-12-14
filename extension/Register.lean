import extension.Demand

/- A unary unfolding keeps its payload available in every finite
   reduct. No two-sided pruning test on the template distinguishes
   wrapped inputs, even when the development stage is fixed. -/
namespace RangeH.Marks
open Tm Guard Frontier

namespace Register

def node (x : Tm) := lam (ap (v 0) (wk x))
def gen := lam (lam (node (ap (ap (v 1) (v 1)) (v 0))))
def run (x) := ap (ap gen gen) x
def next := lam (node (run (v 0)))
def hide (x) := ap next x

variable {x y t u a b : Tm} {k : Bool}

theorem hideClosed (p : Closed x) : Closed (hide x) :=
  ⟨by simp [next,node,run,gen,wk,ren,inc,Bdd],p⟩

theorem start (x) : Red (run x) (hide x) := (Red.beta _ _).ap (.refl _)
theorem unfold (x) : Red (hide x) (node (run x)) := Red.beta _ _
theorem develop (x) : pass (hide x) = node (hide (pass x)) := rfl

private theorem alive (x) : Sol (run x) :=
  Sol.back (.under (.app (.var 0 _))) ((start x).trans (unfold x))

private theorem peel (r : Red (run x) t) :
    (∃ f u, t = ap f u ∧ Red x u) ∨
      (∃ u, t = lam (ap (v 0) u) ∧ Red (wk (run x)) u) := by
  rcases splitApp r with ⟨f,u,e,_,s⟩|⟨b,p,q⟩
  · exact .inl ⟨_,_,e,s⟩
  have d : Red next (lam b) :=
    forceLam (f := gen) (b := lam (node (ap (ap (v 1) (v 1)) (v 0)))) (fun _ h => h) p
  have w : Red (node (run x)) t := (contract (x := x) d).trans q
  obtain ⟨_,rfl,s⟩ := splitLam w
  obtain ⟨_,_,rfl,i,j⟩ := splitNeutral (.var 0) s
  have fixed {u t} (h : Red u t) (e : u = v 0) : t = v 0 := by
    induction h with
    | refl => exact e
    | step p _ ih => subst_vars; cases p; exact ih rfl
  rw [fixed i rfl]
  exact .inr ⟨_,rfl,j⟩

private theorem unshift (x) : ren Nat.pred (wk x) = x := by
  rw [wk,ren_ren]
  exact ren_id x

private theorem scale (x) (r) : depth (ren r x) = depth x := by
  induction x generalizing r with
  | v => rfl
  | lam _ ih => rw [ren,depth,depth,ih]
  | ap _ _ ih ik => rw [ren,depth,depth,ih,ik]

/-- A finite certificate between the unfoldings gives a certificate
    of the same kind between the payloads, also for open payloads. -/
theorem reflect {n} (r : Red (run x) a) (s : Red (run y) b) (p : Shape k a b)
    (bound : depth a < n) : ∃ u v, Red x u ∧ Red y v ∧ Shape k u v := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    have h := (alive x).fwd r
    rcases peel r with ⟨_,_,rfl,i⟩|⟨u,rfl,i⟩ <;>
      rcases peel s with ⟨_,_,rfl,j⟩|⟨v,rfl,j⟩
    · cases p with
      | erase z _ => exact (z h).elim
      | app _ t => exact ⟨_,_,i,j,t⟩
    · cases p with | erase z _ => exact (z h).elim
    · cases p with | erase z _ => exact (z h).elim
    cases p with
    | erase z _ => exact (z h).elim
    | abs p =>
      cases p with
      | erase z _ => exact (z (.app (.var 0 _))).elim
      | app _ p =>
        have l := i.mapRen Nat.pred
        have m := j.mapRen Nat.pred
        rw [unshift] at l m
        exact ih l m (p.mapRen Nat.pred) (by rw [scale]; simp only [depth] at bound; omega)

theorem equal : H (hide x) (hide y) ↔ H x y := by
  constructor
  · intro h
    obtain ⟨_,_,r,s,p⟩ := h.join
    exact Join.eqH (reflect ((start _).trans r) ((start _).trans s) p (Nat.lt_succ_self _))
  exact fun h => .app (.refl _) h

theorem order : Below (hide x) (hide y) ↔ Below x y := by
  constructor
  · intro h
    obtain ⟨_,_,r,s,p⟩ := h.directed
    exact Directed.below (reflect ((start _).trans r) ((start _).trans s) p (Nat.lt_succ_self _))
  exact fun h => .app (.refl _) h

theorem shape : Shape k (hide x) (hide y) ↔ Shape k x y := by
  constructor
  · intro p
    cases p with
    | app _ p => exact p
    | erase z _ => exact (z ((alive x).fwd (start x))).elim
  exact fun p => .app (.refl _ _) p

private theorem nodeShape : Shape k (node x) (node y) ↔ Shape k x y := by
  constructor
  · intro p
    cases p with
    | erase z _ => exact (z (.under (.app (.var 0 _)))).elim
    | abs p =>
      cases p with
      | erase z _ => exact (z (.app (.var 0 _))).elim
      | app _ p => simpa only [unshift] using p.mapRen Nat.pred
  exact fun p => .abs (.app (.var _) (p.mapRen Nat.succ))

private theorem apEq (p : x = y) (q : a = b) : ap x a = ap y b := by rw [p,q]

theorem passRen (x) (r) : pass (ren r x) = ren r (pass x) := by
  induction x generalizing r with
  | v => rfl
  | lam _ ih => exact congrArg lam (ih _)
  | ap f x ih ik =>
    cases f with
    | v | ap => exact apEq (ih r) (ik r)
    | lam b =>
      change inst (pass (ren (inc r) b)) (pass (ren r x)) = ren r (inst (pass b) (pass x))
      rw [ren_inst,ik,show pass (ren (inc r) b) = ren (inc r) (pass b) from
        Tm.lam.inj (ih r)]

private theorem nodePasses (x) (n) : passes n (node x) = node (passes n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h : pass (node x) = node (pass x) :=
      congrArg (fun t => lam (ap (v 0) t)) (passRen x Nat.succ)
    rw [passes,h,ih,passes]

theorem stages (n) :
    Shape k (passes n (hide x)) (passes n (hide y)) ↔
    Shape k (passes n x) (passes n y) := by
  induction n generalizing x y with
  | zero => exact shape
  | succ n ih =>
    rw [passes,passes,develop,develop,nodePasses,nodePasses,nodeShape,ih]; rfl

theorem sync : Sync (hide x) (hide y) ↔ Sync x y := by
  unfold Sync
  exact exists_congr fun n => stages n

/-- A substitution by terms with no lambda at the root creates no
    new redex in the template in the current parallel round. -/
theorem passSub (t) {s : Env} (h : ∀ i b, s i ≠ lam b) :
    pass (sub s t) = sub (fun i => pass (s i)) (pass t) := by
  induction t generalizing s with
  | v => rfl
  | lam b ih =>
    have p : ∀ i b, up s i ≠ lam b := by
      intro i b
      cases i with
      | zero => intro e; cases e
      | succ i =>
        change wk (s i) ≠ _
        cases e : s i with
        | v | ap => intro z; cases z
        | lam => exact (h i _ e).elim
    have e : (fun i => pass (up s i)) = up (fun i => pass (s i)) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact passRen _ _
    exact congrArg lam ((ih p).trans (congrArg (fun r => sub r (pass b)) e))
  | ap f x ih ik =>
    cases f with
    | v i =>
      change pass (ap (s i) (sub s x)) = ap (pass (s i)) (sub _ (pass x))
      rw [← ik h]
      cases e : s i with
      | v | ap => rfl
      | lam => exact (h i _ e).elim
    | ap => exact apEq (ih h) (ik h)
    | lam b =>
      change inst (pass (sub (up s) b)) (pass (sub s x)) =
        sub _ (inst (pass b) (pass x))
      rw [sub_inst,ik h,show pass (sub (up s) b) = sub (up (fun i => pass (s i))) (pass b)
        from Tm.lam.inj (ih h)]

private def expand : Env := push (node (v 0)) (fun i => v (i+1))

private def frame : Nat → Tm → Tm
  | 0, t => t
  | n+1, t => frame n (sub expand (pass t))

private theorem frameApprox (p : Approx u t) (n) : Approx (frame n u) (frame n t) := by
  induction n generalizing t u with
  | zero => exact p
  | succ n ih => exact ih ((passesApprox p 1).mapSub (fun _ => .refl _ _))

private theorem contextPass (x t) :
    pass (inst t (hide x)) = inst (sub expand (pass t)) (hide (pass x)) := by
  have h : ∀ i b, push (hide x) v i ≠ lam b := by
    intro i b e
    cases i <;> cases e
  rw [inst,inst,passSub t h,sub_sub]
  congr 1
  funext i
  cases i with
  | zero => exact develop x
  | succ => rfl

private theorem contextStages (x t n) :
    passes n (inst t (hide x)) = inst (frame n t) (hide (passes n x)) := by
  induction n generalizing t x with
  | zero => rfl
  | succ n ih => rw [passes,contextPass,ih]; rfl

private theorem headMap {s r : Env}
    (e : ∀ i, (∃ j, s i = v j ∧ r i = v j) ∨
      ∃ a b, s i = hide a ∧ r i = hide b) (t) :
    (Neutral (sub s t) → Neutral (sub r t)) ∧ (Hnf (sub s t) → Hnf (sub r t)) := by
  induction t generalizing s r with
  | v i =>
    rw [sub,sub]
    rcases e i with ⟨_,h,k⟩|⟨_,_,h,k⟩
    · rw [h,k]; exact ⟨id,id⟩
    rw [h,k]
    have h (a) (p : Neutral (hide a)) : False := by
      cases p with | app p => cases p
    refine ⟨fun p => (h _ p).elim,?_⟩
    intro p
    cases p with | neu p => exact (h _ p).elim
  | ap _ _ ih _ =>
    have k := (ih e).1
    rw [sub,sub]
    constructor
    · intro p; cases p with | app p => exact .app (k p)
    intro p
    cases p with | neu p => cases p with | app p => exact .neu (.app (k p))
  | lam _ ih =>
    rw [sub,sub]
    constructor
    · intro p; cases p
    intro p
    cases p with
    | neu p => cases p
    | abs p =>
      refine .abs ((ih (s := up s) (r := up r) ?_).2 p)
      intro i
      cases i with
      | zero => exact .inl ⟨_,rfl,rfl⟩
      | succ i =>
        change (∃ j, wk (s i) = v j ∧ wk (r i) = v j) ∨
          ∃ a b, wk (s i) = hide a ∧ wk (r i) = hide b
        rcases e i with ⟨j,h,k⟩|⟨a,b,h,k⟩
        · rw [h,k]; exact .inl ⟨_,rfl,rfl⟩
        rw [h,k]; exact .inr ⟨wk a,wk b,rfl,rfl⟩

/-- Even allowing open terms in the template and the payload, head
    convergence after substitution is independent of the payload. -/
theorem head (x y t) : Sol (inst t (hide x)) → Sol (inst t (hide y)) := by
  intro p
  obtain ⟨n,h⟩ := p.eventually
  apply Sol.back _ (passesRed _ n)
  rw [contextStages] at h ⊢
  refine ((headMap (s := push (hide (passes n x)) v) (r := push (hide (passes n y)) v)
    ?_ (frame n t)).2 h).sol
  intro i
  cases i with
  | zero => exact .inr ⟨_,_,rfl,rfl⟩
  | succ i => exact .inl ⟨_,rfl,rfl⟩

private theorem twinMap {s r : Env} (e : ∀ t, Sol (sub s t) ↔ Sol (sub r t))
    (p : Approx u t) (h : Twin (sub s u) (sub s t)) : Twin (sub r u) (sub r t) := by
  have both {s r : Env} (e : ∀ t, Sol (sub s t) ↔ Sol (sub r t))
      {u t} (a : ¬ Sol (sub s u)) (b : true = true → ¬ Sol (sub s t)) :
      Twin (sub r u) (sub r t) :=
    .erase (fun z => a ((e _).mpr z)) (fun i z => b i ((e _).mpr z))
  induction p generalizing s r with
  | var => exact .refl _ _
  | erase w _ =>
    exact .erase (fun a => w (Sol.pull a)) (fun _ b => w (Sol.pull (h.flip.sol ((e _).mpr b))))
  | @app f g a b p q ih ik =>
    rw [sub,sub] at h
    cases h with
    | erase x y => exact both e (u := ap f a) (t := ap g b) x y
    | app h k => exact .app (ih e h) (ik e k)
  | @abs u t p ih =>
    rw [sub,sub] at h
    cases h with
    | erase x y => exact both e (u := lam u) (t := lam t) x y
    | abs h =>
      have body (t) : Sol (lam t) ↔ Sol t :=
        ⟨fun p => by cases p with | under p => exact p,Eval.under⟩
      exact .abs (ih (s := up s) (r := up r) (fun t => by
        simpa only [sub,body] using e (lam t)) h)

/-- Every test on the template gives the same answer at every stage,
    even if its two payloads are unrelated. -/
theorem template (p : Approx u t) (x y n) :
    Twin (passes n (inst u (hide x))) (passes n (inst t (hide x))) →
    Twin (passes n (inst u (hide y))) (passes n (inst t (hide y))) := by
  rw [contextStages,contextStages,contextStages,contextStages]
  exact twinMap (s := push (hide (passes n x)) v) (r := push (hide (passes n y)) v)
    (fun t => ⟨head _ _ t,head _ _ t⟩) (frameApprox p n)

theorem demands (x y) : Demand (hide x) u t ↔ Demand (hide y) u t := by
  have transfer (x y) {u} (p : Approx u t) (h : Sync (inst u (hide x)) (inst t (hide x))) :
      Sync (inst u (hide y)) (inst t (hide y)) := by
    obtain ⟨n,e⟩ := h
    exact ⟨n,template p x y n e⟩
  have move (x y) (p : Demand (hide x) u t) : Demand (hide y) u t :=
    ⟨p.1,transfer x y p.1 p.2.1,fun _ e h => p.2.2 e (transfer y x e h)⟩
  exact ⟨move x y,move y x⟩

theorem gap :
    Closed (hide bot) ∧ Closed (hide ident) ∧ Approx (hide bot) (hide ident) ∧
      (¬ Below (hide ident) (hide bot)) ∧ (¬ H (hide bot) (hide ident)) ∧
      (∀ u t, Demand (hide bot) u t ↔ Demand (hide ident) u t) :=
  ⟨hideClosed co,hideClosed ci,shape.mpr (.erase not_sol_bot (by simp)),
    fun h => not_sol_bot (belowSol (order.mp h) sol_ident),fun h => H.neBot (equal.mp h).symm,
    fun _ _ => demands _ _⟩

private def Rigid (a : Tm) := ∀ ⦃b⦄, Approx a b → b = a

private theorem rigidVar (i) : Rigid (v i) := by
  intro b h
  cases h with
  | var => rfl
  | erase e _ => exact (e (.var _ _)).elim

private theorem rigidAbs (s : Sol x) (p : Rigid x) : Rigid (lam x) := by
  intro b h
  cases h with
  | abs e => exact congrArg lam (p e)
  | erase e _ => exact (e (.under s)).elim

private theorem rigidApp (s : Sol (ap x y)) (p : Rigid x) (q : Rigid y) :
    Rigid (ap x y) := by
  intro b h
  cases h with
  | app a b => exact apEq (p a) (q b)
  | erase e _ => exact (e s).elim

private theorem fixedGen : Rigid gen :=
  rigidAbs (.under (.under (.app (.var 0 _))))
    (rigidAbs (.under (.app (.var 0 _)))
      (rigidAbs (.app (.var 0 _)) (rigidApp (.app (.var 0 _)) (rigidVar 0)
        (rigidApp (.app (.app (.var 2 _)))
          (rigidApp (.app (.var 2 _)) (rigidVar 2) (rigidVar 2)) (rigidVar 1)))))

private theorem fixedNext : Rigid next :=
  rigidAbs (.under (.app (.var 0 _)))
    (rigidAbs (.app (.var 0 _)) (rigidApp (.app (.var 0 _)) (rigidVar 0)
      (rigidApp (alive (v 1)) (rigidApp (alive (v 1)).left fixedGen fixedGen) (rigidVar 1))))

/-- The image is a single structural upper cone. No assertion
    about all terms above the base under Below is needed. -/
theorem cone : Approx (hide bot) a ↔ ∃ x, a = hide x := by
  constructor
  · intro p
    cases p with
    | erase z _ => exact (z ((alive bot).fwd (start bot))).elim
    | app i _ => rw [fixedNext i]; exact ⟨_,rfl⟩
  rintro ⟨x,rfl⟩
  exact shape.mpr (.erase not_sol_bot (by simp))

/-- Testing only the terms in this fixed cone is equivalent to testing
    the entire original comparison. All its template profiles coincide. -/
theorem criterion : AntisymmetricH ↔
    ∀ a b, Approx (hide bot) a → Approx (hide bot) b → Below a b → Below b a → H a b := by
  constructor
  · exact fun h a b _ _ => h a b
  intro h x y p q
  exact equal.mp (h _ _ (cone.mpr ⟨x,rfl⟩) (cone.mpr ⟨y,rfl⟩) (order.mpr p) (order.mpr q))

end Register
end RangeH.Marks
