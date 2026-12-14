import extension.RunLoss

/- A locality test for the obstruction. When following an address from
   the root, only abstractions below the first argument edge count. -/
namespace RangeH.Marks.Clock
open Tm Frontier

inductive Context where
  | hole
  | abs (c : Context)
  | left (c : Context) (a : Tm)
  | right (f : Tm) (c : Context)

def Context.atTerm : Context → Tm → Tm
  | .hole, t => t
  | .abs c, t => lam (c.atTerm t)
  | .left c a, t => ap (c.atTerm t) a
  | .right f c, t => ap f (c.atTerm t)

def Context.depth : Context → Nat
  | .hole => 0
  | .abs c => c.depth + 1
  | .left c _ | .right _ c => c.depth

def Context.localDepth : Context → Nat
  | .hole => 0
  | .abs c | .left c _ => c.localDepth
  | .right _ c => c.depth

structure Contraction where
  ctx : Context
  body : Tm
  arg : Tm

def Contraction.start (p : Contraction) := p.ctx.atTerm (ap (lam p.body) p.arg)
def Contraction.finish (p : Contraction) := p.ctx.atTerm (inst p.body p.arg)
def Contraction.escapes (p : Contraction) :=
  ∃ k w, Turns k (inst p.body p.arg) w ∧ Outside p.ctx.localDepth w

inductive Serial : Tm → List Contraction → Tm → Prop where
  | nil (t) : Serial t [] t
  | cons (p : Contraction) {ps u} : Serial p.finish ps u → Serial p.start (p::ps) u

variable {a b f g x y t u v w : Tm} {c : Context} {p : Contraction}
  {ps qs : List Contraction} {n m k d : Nat}

theorem Context.red (c : Context) (h : Red t u) : Red (c.atTerm t) (c.atTerm u) := by
  induction c with
  | hole => exact h
  | abs _ i => exact i.lam
  | left _ _ i => exact i.apL
  | right _ _ i => exact i.apR

theorem Contraction.red (p : Contraction) : Red p.start p.finish :=
  p.ctx.red (.beta _ _)

theorem Context.layer (h : Turns k (inst b x) w) (l : Outside (c.depth+d) w) :
    Layer d (c.atTerm (ap (lam b) x)) (c.atTerm (inst b x)) := by
  induction c generalizing d with
  | hole =>
    rw [Context.depth,Nat.zero_add] at l
    exact .beta _ _ h l
  | abs c i =>
    rw [Context.depth,show c.depth+1+d=c.depth+(d+1) by omega] at l
    exact .abs (i l)
  | left _ _ i => exact .app (i l) (.refl _ _)
  | right _ _ i => exact .app (.refl _ _) (i l)

theorem Context.outer (h : Turns k (inst b x) w) (l : Outside c.localDepth w) :
    OuterLayer (c.atTerm (ap (lam b) x)) (c.atTerm (inst b x)) := by
  induction c with
  | hole => exact .layer (.root _ _)
  | abs _ i => exact .abs (i l)
  | left _ _ i => exact .left _ (i l)
  | right _ _ => exact .layer (.app (.refl _ _) (Context.layer h l))

theorem Contraction.budget (h : p.escapes) : Budget 1 p.start p.finish := by
  obtain ⟨_,_,i,j⟩ := h
  have l : Layers 1 p.start p.finish := .next (Context.outer i j) (.nil _)
  exact l.budget

theorem Serial.red (h : Serial t ps u) : Red t u := by
  induction h with
  | nil => exact .refl _
  | cons p _ i => exact p.red.trans i

theorem Serial.append (h : Serial t ps u) (q : Serial u qs w) :
    Serial t (ps++qs) w := by
  induction h with
  | nil => exact q
  | cons p _ i => exact .cons p (i q)

private theorem wrap (h : Serial t ps u) (F : Tm → Tm) (C : Context → Context)
    (ok : ∀ c a, F (Context.atTerm c a) = (C c).atTerm a) :
    ∃ qs, Serial (F t) qs (F u) := by
  induction h with
  | nil => exact ⟨_,.nil _⟩
  | cons p _ i =>
    obtain ⟨_,i⟩ := i
    unfold Contraction.start
    rw [ok]
    unfold Contraction.finish at i
    rw [ok] at i
    exact ⟨_,.cons ⟨C p.ctx,p.body,p.arg⟩ i⟩

theorem serialExists (h : Red t u) : ∃ ps, Serial t ps u := by
  replace h := red_iff_beta.mp h
  induction h with
  | refl => exact ⟨_,.nil _⟩
  | beta b x => exact ⟨_,.cons ⟨.hole,b,x⟩ (.nil _)⟩
  | abs _ i =>
    obtain ⟨_,i⟩ := i
    exact wrap i _ .abs (fun _ _ => rfl)
  | left x _ i =>
    obtain ⟨_,i⟩ := i
    exact wrap i (fun t => ap t x) (fun c => .left c x) (fun _ _ => rfl)
  | right x _ i =>
    obtain ⟨_,i⟩ := i
    exact wrap i (ap x) (.right x) (fun _ _ => rfl)
  | trans _ _ i j =>
    obtain ⟨_,i⟩ := i
    obtain ⟨_,j⟩ := j
    exact ⟨_,i.append j⟩

theorem Serial.budget (h : Serial t ps u) (e : ∀ p ∈ ps, p.escapes) :
    Budget ps.length t u := by
  induction h with
  | nil => exact Layers.budget (.nil _)
  | cons p _ i =>
    rw [List.length_cons,Nat.add_comm]
    exact (Contraction.budget (e _ (by simp))).trans (i (fun _ m => e _ (by simp [m])))

/-- This is a single contraction in its actual surrounding context.
    Only the test for the escaping variables looks at its contractum
    in isolation. -/
def Persistent (p : Contraction) :=
  0 < p.ctx.localDepth ∧
  (∀ k w, Turns k (inst p.body p.arg) w → ¬ Outside p.ctx.localDepth w) ∧
  ∀ n, ∃ k, n < k ∧ Loss p.start p.finish k

theorem persistentOfUnlimited (e : ¬ Limited p.start p.finish) : Persistent p := by
  have h : ¬ p.escapes := fun l => e ⟨_,Contraction.budget l⟩
  refine ⟨?_,fun k w r t => h ⟨k,w,r,t⟩,?_⟩
  · by_cases d : p.ctx.localDepth = 0
    · exact (h ⟨0,_,.nil _,d.symm ▸ Outside.zero _⟩).elim
    omega
  intro n
  apply Classical.byContradiction
  intro k
  exact e ⟨n,p.red,fun i l => Nat.le_of_not_lt (fun z => k ⟨i,z,l⟩)⟩

theorem Serial.persistent (h : Serial t ps u) (e : ¬ Limited t u) :
    ∃ p ∈ ps, Persistent p := by
  induction h with
  | nil => exact (e ⟨_,Layers.budget (.nil _)⟩).elim
  | cons p _ i =>
    by_cases d : Limited p.start p.finish
    · obtain ⟨q,l,g⟩ := i (fun t => e (d.trans t))
      exact ⟨q,List.mem_cons_of_mem _ l,g⟩
    exact ⟨_,List.mem_cons_self, persistentOfUnlimited d⟩

/-- The two steps are fixed before choosing any lower bound on loss. -/
theorem Disagree.persistent (e : Disagree x y u v) (l : Serial x ps u) (r : Serial y qs v) :
    (∃ p ∈ ps, Persistent p) ∧ (∃ q ∈ qs, Persistent q) := by
  obtain ⟨g,h,k,z,b⟩ := e
  exact ⟨l.persistent (fun t => b (limitedAgreement g h k z (.inl t))),
    r.persistent (fun t => b (limitedAgreement g h k z (.inr t)))⟩

theorem intervalPersistent (l : Serial t ps u) (r : Serial t qs v) (a : Approx v x)
    (b : Approx x u) (e : ¬ H v x) :
    (∃ p ∈ ps, Persistent p) ∧ (∃ q ∈ qs, Persistent q) :=
  Disagree.persistent ⟨.refl _ _,l.red,r.red,approxTrans a b,
    fun d => e (d.2.interval a b).eqH⟩ l r

/-- Independent reductions on disjoint subterms. Each part is tested
    for bounded loss only after removing the surrounding context. -/
inductive Flat : Tm → Tm → Prop where
  | part {s₁ s₂} : Limited s₁ s₂ → Flat s₁ s₂
  | abs {s₁ s₂} : Flat s₁ s₂ → Flat (lam s₁) (lam s₂)
  | app {s₁ s₂ t₁ t₂} : Flat s₁ s₂ → Flat t₁ t₂ → Flat (ap s₁ t₁) (ap s₂ t₂)

theorem Flat.refl (t) : Flat t t := .part ⟨_,Layers.budget (.nil _)⟩

theorem Flat.beta (b x) : Flat (ap (lam b) x) (inst b x) :=
  .part ⟨1,Layers.budget (.next (.layer (.root _ _)) (.nil _))⟩

theorem Flat.single (p : Contraction) : Flat p.start p.finish := by
  unfold Contraction.start Contraction.finish
  induction p.ctx with
  | hole => exact .beta _ _
  | left _ _ i => exact .app i (.refl _)
  | right _ _ i => exact .app (.refl _) i
  | abs _ i => exact .abs i

theorem Flat.red (p : Flat t u) : Red t u := by
  induction p with
  | part h => obtain ⟨_,h,_⟩ := h; exact h
  | abs _ i => exact i.lam
  | app _ _ i j => exact i.ap j

theorem flatAgreement (l : Approx x y) (p : Flat x u) (q : Flat y v) (r : Approx v u) :
    Sync x y ∧ Sync v u := by
  apply Classical.byContradiction
  induction l generalizing u v with
  | erase e _ =>
    intro h
    exact e (Disagree.sol ⟨.erase e (by simp),p.red,q.red,r,h⟩)
  | var i =>
    cases p with | part k =>
    exact fun h => h (limitedAgreement (.var _) (Flat.part k).red q.red r (.inl k))
  | abs l ih =>
    intro h
    have d : Disagree _ _ _ _ := ⟨.abs l,p.red,q.red,r,h⟩
    have s := ((Shape.abs l).sol d.sol).fwd q.red
    cases p with
    | part k => exact h (limitedAgreement (.abs l) (Flat.part k).red q.red r (.inl k))
    | abs p =>
      cases q with
      | part k => exact h (limitedAgreement (.abs l) p.red.lam (Flat.part k).red r (.inr k))
      | abs q =>
        cases r with
        | erase e => exact e s
        | abs r => exact ih p q r (fun z => h ⟨z.1.abs l,z.2.abs r⟩)
  | app l k i j =>
    intro h
    have d : Disagree _ _ _ _ := ⟨.app l k,p.red,q.red,r,h⟩
    have s := ((Shape.app l k).sol d.sol).fwd q.red
    cases p with
    | part e => exact h (limitedAgreement (.app l k) (Flat.part e).red q.red r (.inl e))
    | app p a =>
      cases q with
      | part e => exact h (limitedAgreement (.app l k) (p.red.ap a.red) (Flat.part e).red r (.inr e))
      | app q b =>
        cases r with
        | erase e => exact e s
        | app g w =>
          exact i p q g (fun z => j a b w (fun t =>
            h ⟨z.1.app l t.1 k,z.2.app g t.2 w⟩))

theorem flatInterval (p : Flat t u) (q : Flat t v) (l : Approx v x) (r : Approx x u) :
    Sync v x ∧ H v x := by
  have a := (flatAgreement (.refl _ _) p q (approxTrans l r)).2.interval l r
  exact ⟨a,a.eqH⟩


/-- Fix the two reducts before quantifying over all certificates
    of the reverse comparison and all their serializations. -/
theorem persistentWitness (l : Below x y) (r : Below y x) (e : ¬ H x y) :
    ∃ a b, Red x a ∧ Red y b ∧ Approx a b ∧ Below b a ∧
      ∀ u v ps qs, Serial a ps u → Serial b qs v → Approx v u →
      (∃ p ∈ ps, Persistent p) ∧ (∃ q ∈ qs, Persistent q) := by
  obtain ⟨_,_,h,k,g⟩ := l.directed
  refine ⟨_,_,h,k,g,(Below.congr k.eqH h.eqH).mp r,?_⟩
  intro u v ps qs d t m
  exact Disagree.persistent ⟨g,d.red,t.red,m,
    fun j => e (h.eqH.trans (j.1.eqH.trans k.eqH.symm))⟩ d t

end RangeH.Marks.Clock
