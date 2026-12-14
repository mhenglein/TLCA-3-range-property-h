import extension.CompleteRuns

/- A disjoint layer extends weak β (Çağman and Hindley). Selected
   redexes may use local variables provided a fixed number of further
   root events eliminates those dependencies. -/
namespace RangeH.Marks.Clock
open Tm

/-- None of the innermost d surrounding binders is used in z. -/
def Outside (d : Nat) (z : Tm) := ∃ b, z = ren (· + d) b

section
variable {a b c f g x y t u w : Tm} {n m d k : Nat}

theorem Outside.zero (t) : Outside 0 t := ⟨t,(ren_id t).symm⟩

theorem Outside.weaken (p : Outside d t) (l : m ≤ d) : Outside m t := by
  obtain ⟨b,rfl⟩ := p
  refine ⟨ren (· + (d-m)) b,?_⟩
  rw [ren_ren]
  exact congrArg (fun r => ren r b) (funext fun i => by omega)

theorem Outside.wk (p : Outside d t) : Outside (d+1) (RangeH.wk t) := by
  obtain ⟨b,rfl⟩ := p
  exact ⟨b,ren_ren b Nat.succ _⟩

theorem Outside.subst (p : Outside d t) {s r : Env}
    (l : ∀ i, d ≤ i → s i = r i ∧ Outside m (s i)) :
    sub s t = sub r t ∧ Outside m (sub s t) := by
  obtain ⟨b,rfl⟩ := p
  rw [sub_ren,sub_ren]
  have h := fun i => l (i+d) (by omega)
  refine ⟨congrArg (fun e => sub e b) (funext fun i => (h i).1),?_⟩
  refine ⟨sub (fun i => (h i).2.choose) b,?_⟩
  rw [ren_sub]
  exact congrArg (fun e => sub e b) (funext fun i => (h i).2.choose_spec)

theorem Turn.subst (h : Turn t u) (s) : Turn (sub s t) (sub s u) := by
  induction h with
  | beta => rw [sub_inst]; exact .beta _ _
  | more _ _ i j => exact .more i j

theorem Turns.subst (h : Turns n t u) (s) : Turns n (sub s t) (sub s u) := by
  induction h with
  | nil => exact .nil _
  | next h _ i => exact .next (h.subst _) i

theorem Turn.source (h : Turn t x) : ∃ f a, t = ap f a := by
  cases h <;> exact ⟨_,_,rfl⟩

/-- The end of a selected contraction and its counterpart reach
    the same term after k further events. -/
def Catch (d : Nat) (t u : Tm) :=
  Red t u ∧ ∃ x z k, Turn t x ∧ Turns k x z ∧ Turns k u z ∧ Outside d z

theorem Catch.erase (h : Catch d t u) (q : Turn t y) :
    ∃ k z, Turns k y z ∧ Turns k u z := by
  obtain ⟨_,_,_,_,e,p,r,_⟩ := h
  cases e.unique q
  exact ⟨_,_,p,r⟩

theorem Catch.subst (p : Catch d t u) {s r : Env} (h : ∀ i, Red (s i) (r i))
    (l : ∀ i, d ≤ i → s i = r i ∧ Outside m (s i)) :
    Catch m (sub s t) (sub r u) := by
  obtain ⟨e,_,z,_,a,b,c,p⟩ := p
  obtain ⟨g,j⟩ := p.subst l
  exact ⟨e.mapSub h,_,_,_,a.subst _,b.subst _,g.symm ▸ c.subst r,j⟩

end

inductive Layer : Nat → Tm → Tm → Prop where
  | var {d} (i) : Layer d (v i) (v i)
  | app {d f g a b} : Layer d f g → Layer d a b → Layer d (ap f a) (ap g b)
  | abs {d a b} : Layer (d+1) a b → Layer d (lam a) (lam b)
  | hit {d t u} : Catch d t u → Layer d t u

variable {a b c f g x y t u w : Tm} {n m d k : Nat}

theorem Layer.beta (b x) (h : Turns k (inst b x) t) (p : Outside d t) :
    Layer d (ap (lam b) x) (inst b x) :=
  .hit ⟨.beta _ _,_,_,_,.beta _ _,h,h,p⟩

theorem Layer.root (b x) : Layer 0 (ap (lam b) x) (inst b x) :=
  .beta b x (.nil _) (.zero _)

theorem Layer.weak (b x) (d) :
    Layer d (ren (· + d) (ap (lam b) x)) (ren (· + d) (inst b x)) := by
  rw [ren_inst]
  exact .beta _ _ (.nil _) ⟨inst b x,(ren_inst _ _ _).symm⟩

theorem Layer.refl (d t) : Layer d t t := by
  induction t generalizing d with
  | v => exact .var _
  | ap _ _ i j => exact .app (i _) (j _)
  | lam _ i => exact .abs (i _)

theorem Layer.red (p : Layer d t u) : Red t u := by
  induction p with
  | var => exact .refl _
  | app _ _ i j => exact i.ap j
  | abs _ i => exact i.lam
  | hit h => exact h.1

theorem Layer.weaken (p : Layer d t u) (l : m ≤ d) : Layer m t u := by
  induction p generalizing m with
  | var => exact .var _
  | app _ _ i j => exact .app (i l) (j l)
  | abs _ i => exact .abs (i (Nat.succ_le_succ l))
  | hit h =>
    obtain ⟨r,_,_,_,e,a,b,c⟩ := h
    exact .hit ⟨r,_,_,_,e,a,b,c.weaken l⟩

theorem Layer.rename (p : Layer d t u) {r} (l : ∀ i, d ≤ i → m ≤ r i) :
    Layer m (ren r t) (ren r u) := by
  induction p generalizing r m with
  | var => exact .var _
  | app _ _ i j => exact .app (i l) (j l)
  | abs _ i =>
    apply Layer.abs
    apply i
    intro z h
    cases z with
    | zero => omega
    | succ => exact Nat.succ_le_succ (l _ (Nat.le_of_succ_le_succ h))
  | @hit d t u h =>
    rw [← sub_id (ren r t),← sub_id (ren r u),sub_ren,sub_ren]
    apply Layer.hit (h.subst (fun _ => .refl _) ?_)
    intro i e
    refine ⟨rfl,v (r i-m),?_⟩
    have := l i e
    simp only [ren]; congr 1; omega

theorem Layer.subst (p : Layer d t u) {s r : Env} (k : ∀ i, Layer m (s i) (r i))
    (l : ∀ i, d ≤ i → s i = r i ∧ Outside m (s i)) :
    Layer m (sub s t) (sub r u) := by
  induction p generalizing s r m with
  | var => exact k _
  | app _ _ i j => exact .app (i k l) (j k l)
  | abs _ i =>
    apply Layer.abs
    apply i
    · intro z
      cases z with
      | zero => exact .var _
      | succ z => exact (k z).rename (r := Nat.succ) (fun _ h => Nat.succ_le_succ h)
    intro z h
    cases z with
    | zero => omega
    | succ z =>
      obtain ⟨e,g⟩ := l z (Nat.le_of_succ_le_succ h)
      exact ⟨congrArg wk e,g.wk⟩
  | hit p => exact .hit (p.subst (fun i => (k i).red) l)

theorem Layer.plug (h : Layer 1 a b) (k : Layer 0 x y) :
    Layer 0 (inst a x) (inst b y) := by
  apply h.subst
  · intro i
    cases i with
    | zero => exact k
    | succ => exact .var _
  intro i w
  cases i with
  | zero => omega
  | succ => exact ⟨rfl,.zero _⟩

theorem Layer.absInv (p : Layer 0 (lam t) u) :
    ∃ v, u = lam v ∧ Layer 1 t v := by
  cases p with
  | abs k => exact ⟨_,rfl,k⟩
  | hit h => obtain ⟨_,_,_,_,e,_⟩ := h; cases e

theorem Layer.appInv (p : Layer 0 (ap f a) u) :
    Catch 0 (ap f a) u ∨ ∃ g y, u = ap g y ∧ Layer 0 f g ∧ Layer 0 a y := by
  cases p with
  | app h k => exact .inr ⟨_,_,rfl,h,k⟩
  | hit h => exact .inl h

theorem Turns.operator (h : Turns n f g) : Turn (ap f a) x ↔ Turn (ap g a) x := by
  induction h with
  | nil => exact Iff.rfl
  | next h _ ih =>
    constructor
    · intro d
      cases d with
      | beta => cases h
      | more p q => cases p.unique h; exact ih.mp q
    exact fun k => .more h (ih.mpr k)

private theorem Turn.argument (h : Turn t x) (p : Layer 0 a b) :
    ∀ ⦃f⦄, t = ap f a → ∃ y, Turn (ap f b) y ∧ Layer 0 x y := by
  induction h with
  | beta =>
    intro _ e
    cases e
    exact ⟨_,.beta _ _,(Layer.refl _ _).plug p⟩
  | more h _ _ j =>
    intro _ e
    cases e
    obtain ⟨_,l,k⟩ := j rfl
    exact ⟨_,.more h l,k⟩

private theorem Turn.bridge (h : Turn (ap f a) x)
    (z : ∃ k w, Turns k f w ∧ Turns k g w) (p : Layer 0 a b) :
    ∃ y, Turn (ap g b) y ∧ Layer 0 x y := by
  obtain ⟨_,_,i,j⟩ := z
  obtain ⟨_,l,k⟩ := (i.operator.mp h).argument p rfl
  exact ⟨_,j.operator.mpr l,k⟩

private theorem Turn.keep (h : Turn t u) :
    ∀ ⦃f a g b⦄, t = ap f a → Layer 0 f g → Layer 0 a b →
      ∃ v, Turn (ap g b) v ∧ Layer 0 u v := by
  induction h with
  | beta =>
    rintro _ _ _ _ e h k
    cases e
    obtain ⟨_,rfl,p⟩ := h.absInv
    exact ⟨_,.beta _ _,p.plug k⟩
  | more h r i j =>
    intro _ _ _ _ e p q
    cases e
    obtain ⟨_,_,eq⟩ := h.source
    subst_vars
    rcases p.appInv with d|⟨_,_,rfl,g,k⟩
    · exact r.bridge (d.erase h) q
    obtain ⟨_,t,l⟩ := i rfl g k
    obtain ⟨_,r,w⟩ := j rfl l q
    exact ⟨_,.more t r,w⟩

theorem Layer.project (p : Layer 0 t u) (h : Turn t x) :
    (∃ k z, Turns k x z ∧ Turns k u z) ∨ ∃ y, Turn u y ∧ Layer 0 x y := by
  obtain ⟨_,_,rfl⟩ := h.source
  rcases p.appInv with d|⟨_,_,rfl,g,k⟩
  · exact .inl (d.erase h)
  exact .inr (h.keep rfl g k)

/-- Before entering an argument we may also descend freely through
    operators and binders. This prefix never places a changed term
    in an argument position. -/
inductive OuterLayer : Tm → Tm → Prop where
  | layer {s₁ s₂} : Layer 0 s₁ s₂ → OuterLayer s₁ s₂
  | abs {s₁ s₂} : OuterLayer s₁ s₂ → OuterLayer (lam s₁) (lam s₂)
  | left {s₁ s₂} (z) : OuterLayer s₁ s₂ → OuterLayer (ap s₁ z) (ap s₂ z)

theorem OuterLayer.red (p : OuterLayer t u) : Red t u := by
  induction p with
  | layer p => exact p.red
  | abs _ i => exact i.lam
  | left _ _ i => exact i.apL

theorem OuterLayer.refl (x) : OuterLayer x x := .layer (.refl _ _)

theorem OuterLayer.subst (p : OuterLayer t u) (s) : OuterLayer (sub s t) (sub s u) := by
  induction p generalizing s with
  | layer p => exact .layer (p.subst (fun _ => .refl _ _) (fun _ _ => ⟨rfl,.zero _⟩))
  | abs _ i => exact .abs (i _)
  | left _ _ i => exact .left _ (i _)

theorem OuterLayer.absInv (p : OuterLayer (lam t) u) : ∃ v, u = lam v ∧ OuterLayer t v := by
  cases p with
  | abs k => exact ⟨_,rfl,k⟩
  | layer p =>
    obtain ⟨_,rfl,h⟩ := p.absInv
    exact ⟨_,rfl,.layer (h.weaken (Nat.zero_le _))⟩

private theorem Turn.keepOuterLayer (h : Turn t u) :
    ∀ ⦃f a g⦄, t = ap f a → OuterLayer f g →
      ∃ v, Turn (ap g a) v ∧ OuterLayer u v := by
  induction h with
  | beta =>
    intro _ _ _ e h
    cases e
    obtain ⟨_,rfl,p⟩ := h.absInv
    exact ⟨_,.beta _ _,p.subst _⟩
  | more h r i j =>
    intro _ _ _ e p
    cases e
    cases p with
    | abs => cases h
    | left _ k =>
      obtain ⟨_,t,l⟩ := i rfl k
      obtain ⟨_,d,w⟩ := j rfl l
      exact ⟨_,.more t d,w⟩
    | layer k =>
      obtain ⟨_,d,w⟩ := (Turn.more h r).keep rfl k (.refl _ _)
      exact ⟨_,d,.layer w⟩

theorem OuterLayer.project (p : OuterLayer t u) (h : Turn t x) :
    (∃ k z, Turns k x z ∧ Turns k u z) ∨ ∃ y, Turn u y ∧ OuterLayer x y := by
  cases p with
  | abs => cases h
  | left _ k => exact .inr (h.keepOuterLayer rfl k)
  | layer p =>
    rcases p.project h with d|⟨_,q,r⟩
    · exact .inl d
    exact .inr ⟨_,q,.layer r⟩

theorem Turns.finish (h : Turns n t u) (k : Complete m t x) :
    ∃ i, m = i+n ∧ Complete i u x := by
  induction h generalizing m with
  | nil => exact ⟨_,rfl,k⟩
  | next h _ i =>
    obtain ⟨a,d⟩ := k
    cases a with
    | nil => exact (d _ h).elim
    | next g l =>
      cases g.unique h
      obtain ⟨_,rfl,k⟩ := i ⟨l,d⟩
      exact ⟨_,rfl,k⟩

theorem Turns.close (p : Turns n t w) (q : Turns n u w)
    (h : Complete m t x) (k : Complete d u y) : m = d ∧ x = y := by
  obtain ⟨_,rfl,a⟩ := p.finish h
  obtain ⟨_,rfl,b⟩ := q.finish k
  obtain ⟨rfl,rfl⟩ := a.unique b
  exact ⟨rfl,rfl⟩

/-- Any loss in one layer accounts for the entire layer in the
    remainders. The deleted event is its only loss in this run. -/
theorem OuterLayer.complete (p : OuterLayer t u) (s : Sol t)
    (h : Complete m t x) (k : Complete n u y) :
    (m = n ∧ OuterLayer x y ∧ Separate (OuterLayer) t u) ∨ (m = n+1 ∧ x = y) := by
  have split (e : m = n) : Separate (OuterLayer) t u := by
    intro f a r
    cases r
    cases p with
    | left _ p => exact ⟨_,_,rfl,p,.refl _⟩
    | layer p =>
      rcases p.appInv with d|⟨_,_,rfl,l,t⟩
      · obtain ⟨_,_,_,_,a,b,c,_⟩ := d
        obtain ⟨j,g,l⟩ := (Turns.next a b).finish h
        obtain ⟨r,t,k⟩ := c.finish k
        have := (l.unique k).1
        omega
      exact ⟨_,_,rfl,.layer l,.layer t⟩
  suffices z : (m = n ∧ OuterLayer x y) ∨ (m = n+1 ∧ x = y) from
    z.imp_left (fun ⟨e,h⟩ => ⟨e,h,split e⟩)
  clear split
  obtain ⟨h,d⟩ := h
  induction h generalizing n u with
  | nil =>
    have j := (Complete.project ⟨.nil _,d⟩ s p.red k).2.1
    have e : n = 0 := by omega
    cases e
    cases k.1
    exact .inl ⟨rfl,p⟩
  | next h l i =>
    rcases p.project h with ⟨_,_,b,c⟩|⟨_,r,g⟩
    · have z := b.close c ⟨l,d⟩ k
      exact .inr ⟨by omega,z.2⟩
    obtain ⟨k,w⟩ := k
    cases k with
    | nil => exact (w _ r).elim
    | next q k =>
      cases q.unique r
      rcases i g (s.fwd h.red) ⟨k,w⟩ d with ⟨e,v⟩|⟨e,v⟩
      · exact .inl ⟨by omega,v⟩
      exact .inr ⟨by omega,v⟩

inductive Layers : Nat → Tm → Tm → Prop where
  | nil (z) : Layers 0 z z
  | next {l a₁ a₂ a₃} : OuterLayer a₁ a₂ → Layers l a₂ a₃ → Layers (l+1) a₁ a₃

theorem Layers.red (p : Layers n t u) : Red t u := by
  induction p with
  | nil => exact .refl _
  | next h _ i => exact h.red.trans i

theorem Layers.absInv (p : Layers n (lam t) u) : ∃ v, u = lam v ∧ Layers n t v := by
  generalize e : lam t = a at p
  induction p generalizing t with
  | nil => cases e; exact ⟨_,rfl,.nil _⟩
  | next h _ i =>
    cases e
    obtain ⟨_,rfl,k⟩ := h.absInv
    obtain ⟨_,rfl,j⟩ := i rfl
    exact ⟨_,rfl,.next k j⟩

theorem Layers.project (p : Layers d t u) (s : Sol t)
    (h : Complete m t x) (k : Complete n u y) :
    ∃ i, Layers i x y ∧ i + m = d + n ∧ i ≤ d ∧ (m = n → Separate (Layers d) t u) := by
  induction p generalizing m x with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h.unique k
    refine ⟨0,.nil _,rfl,Nat.le_refl _,?_⟩
    rintro _ _ _ rfl
    exact ⟨_,_,rfl,.nil _,.nil _⟩
  | next p q ih =>
    have a := s.fwd p.red
    obtain ⟨_,_,g⟩ := completeExists a
    obtain ⟨_,b,e,r,l⟩ := ih a g k
    rcases p.complete s h g with ⟨rfl,z,sep⟩|⟨j,rfl⟩
    · refine ⟨_,.next z b,by omega,by omega,?_⟩
      intro mn _ _ eq
      obtain ⟨_,_,rfl,f,d⟩ := sep eq
      obtain ⟨_,_,rfl,h,k⟩ := l mn rfl
      exact ⟨_,_,rfl,.next f h,.next d k⟩
    exact ⟨_,b,by omega,by omega,by intro; omega⟩

end RangeH.Marks.Clock
