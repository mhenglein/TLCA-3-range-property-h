import extension.WeakSteps

/- Compare an arbitrary reduction with itself after each complete run.
   Descend a constructor only when the run lengths tie. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard

/-- Total number of root events lost along one finite descent. A
    complete run can be taken even if it loses no events, since a
    third term can split a positive saving into two nonnegative ones. -/
inductive Loss : Tm → Tm → Nat → Prop where
  | stop (t u) : Loss t u 0
  | under {a b k} : Sol (lam a) → Loss a b k → Loss (lam a) (lam b) k
  | left {f a g b x y k m} : Sol (ap f a) →
      Complete m (ap f a) x → Complete m (ap g b) y →
      Loss f g k → Loss (ap f a) (ap g b) k
  | right {f a g b x y k m} : Sol (ap f a) →
      Complete m (ap f a) x → Complete m (ap g b) y →
      Loss a b k → Loss (ap f a) (ap g b) k
  | run {t u x y i m k} : Sol t →
      Complete (m+i) t x → Complete m u y →
      Loss x y k → Loss t u (k+i)

def Budget (n : Nat) (t u : Tm) := Red t u ∧ ∀ k, Loss t u k → k ≤ n
def Limited (t u : Tm) := ∃ n, Budget n t u

variable {a b c f g x y t u w : Tm} {m n i j k : Nat}

theorem Layers.budget (p : Layers n t u) : Budget n t u := by
  refine ⟨p.red,?_⟩
  intro k h
  induction h generalizing n with
  | stop => omega
  | under _ _ ih =>
    obtain ⟨_,eq,d⟩ := p.absInv
    cases eq
    exact ih d
  | left s h k _ ih =>
    obtain ⟨_,_,_,_,l⟩ := p.project s h k
    obtain ⟨_,_,eq,e,_⟩ := l rfl rfl
    cases eq
    exact ih e
  | right s h k _ ih =>
    obtain ⟨_,_,_,_,l⟩ := p.project s h k
    obtain ⟨_,_,eq,_,e⟩ := l rfl rfl
    cases eq
    exact ih e
  | run s h k _ ih =>
    obtain ⟨_,d,l,_⟩ := p.project s h k
    have := ih d
    omega

/-- Every path factors along any intermediate reduct. -/
theorem Loss.factor (h : Loss t u k) (p : Red t w) (q : Red w u) :
    ∃ i j, Loss t w i ∧ Loss w u j ∧ i+j=k := by
  induction h generalizing w with
  | stop => exact ⟨_,_,.stop _ _,.stop _ _,rfl⟩
  | under s _ ih =>
    obtain ⟨_,rfl,r⟩ := splitLam p
    obtain ⟨_,e,l⟩ := splitLam q
    cases e
    obtain ⟨_,_,h,k,d⟩ := ih r l
    exact ⟨_,_,.under s h,.under (s.fwd p) k,d⟩
  | left s h k _ ih =>
    have a := s.fwd p
    obtain ⟨_,_,g⟩ := completeExists a
    obtain ⟨_,l,d⟩ := h.project s p g
    obtain ⟨_,m,e⟩ := g.project a q k
    cases Nat.le_antisymm l m
    obtain ⟨_,_,rfl,r,_⟩ := d rfl rfl
    obtain ⟨_,_,eq,t,_⟩ := e rfl rfl
    cases eq
    obtain ⟨_,_,i,j,z⟩ := ih r t
    exact ⟨_,_,.left s h g i,.left a g k j,z⟩
  | right s h k _ ih =>
    have a := s.fwd p
    obtain ⟨_,_,g⟩ := completeExists a
    obtain ⟨_,l,d⟩ := h.project s p g
    obtain ⟨_,m,e⟩ := g.project a q k
    cases Nat.le_antisymm l m
    obtain ⟨_,_,rfl,_,r⟩ := d rfl rfl
    obtain ⟨_,_,eq,_,t⟩ := e rfl rfl
    cases eq
    obtain ⟨_,_,i,j,z⟩ := ih r t
    exact ⟨_,_,.right s h g i,.right a g k j,z⟩
  | @run t u x y i m k s h r _ ih =>
    have a := s.fwd p
    obtain ⟨n,v,g⟩ := completeExists a
    obtain ⟨b,l,_⟩ := h.project s p g
    obtain ⟨c,e,_⟩ := g.project a q r
    obtain ⟨_,_,f,z,w⟩ := ih b c
    have d : Complete (n+(m+i-n)) t x := by rwa [show n+(m+i-n) = m+i by omega]
    have j := Eq.mp (congrArg (fun l => Complete l _ v) (show n = m+(n-m) by omega)) g
    exact ⟨_,_,.run s d g f,.run a j r z,by omega⟩

theorem Budget.trans (p : Budget m t w) (q : Budget n w u) : Budget (m+n) t u := by
  refine ⟨p.1.trans q.1,?_⟩
  intro k h
  obtain ⟨_,_,i,j,rfl⟩ := h.factor p.1 q.1
  exact Nat.add_le_add (p.2 _ i) (q.2 _ j)

theorem Limited.trans (p : Limited t w) (q : Limited w u) : Limited t u := by
  obtain ⟨_,p⟩ := p
  obtain ⟨_,q⟩ := q
  exact ⟨_,p.trans q⟩

def Disagree (x y u v : Tm) :=
  Approx x y ∧ Red x u ∧ Red y v ∧ Approx v u ∧ ¬ (Sync x y ∧ Sync v u)

variable {v : Tm}

theorem Disagree.sol (d : Disagree x y u v) : Sol x := by
  obtain ⟨l,p,q,h,k⟩ := d
  apply Classical.byContradiction
  intro a
  have b : ¬ Sol u := fun e => a (e.back p)
  have c : ¬ Sol v := fun e => b (h.sol e)
  exact k ⟨⟨0,.erase a (fun _ e => c (e.fwd q))⟩,⟨0,.erase c (fun _ => b)⟩⟩

/-- A failure at either end forces arbitrarily large cumulative losses
    on both reductions. The two descents can have exactly the same loss. -/
theorem Disagree.unbounded (d : Disagree x y u v) (n : Nat) :
    ∃ k, n ≤ k ∧ Loss x u k ∧ Loss y v k := by
  induction n generalizing x y u v with
  | zero => exact ⟨0,Nat.le_refl _,.stop _ _,.stop _ _⟩
  | succ n outer =>
    induction x generalizing y u v with
    | v i =>
      have s := d.sol
      obtain ⟨l,p,q,r,e⟩ := d
      cases l with
      | erase h => exact (h s).elim
      | var =>
        have same {t} (p : Red (.v i) t) : t = .v i := by
          generalize g : Tm.v i = a at p
          induction p with
          | refl => rfl
          | step h _ ih => cases g; cases h; exact ih rfl
        rw [same p,same q] at e
        exact (e ⟨.refl _,.refl _⟩).elim
    | lam b ih =>
      have s := d.sol
      obtain ⟨l,p,q,r,e⟩ := d
      have a := l.sol s
      have c := a.fwd q
      cases l with
      | erase h => exact (h s).elim
      | abs i =>
        obtain ⟨_,rfl,h⟩ := splitLam p
        obtain ⟨_,rfl,k⟩ := splitLam q
        cases r with
        | erase u => exact (u c).elim
        | abs j =>
          obtain ⟨_,g,w,z⟩ := ih ⟨i,h,k,j,fun t => e ⟨t.1.abs i,t.2.abs j⟩⟩
          exact ⟨_,g,.under s w,.under a z⟩
    | ap f x left right =>
      have s := d.sol
      obtain ⟨l,p,q,r,e⟩ := d
      have a := l.sol s
      have c := a.fwd q
      obtain ⟨m,t,h⟩ := completeExists s
      obtain ⟨i,w,k⟩ := completeExists c
      obtain ⟨_,hx,low,back⟩ := h.matching l s
      obtain ⟨_,kx,high,out⟩ := k.matching r c
      obtain ⟨g,z,sp⟩ := h.project s p kx
      obtain ⟨b,_,sq⟩ := hx.project a q k
      by_cases eq : m = i
      · subst i
        cases l with
        | erase h => exact (h s).elim
        | @app _ f₂ _ _ l j =>
          obtain ⟨g₁,_,rfl,pf,pa⟩ := sp rfl rfl
          obtain ⟨g₂,_,rfl,qf,qa⟩ := sq rfl rfl
          cases r with
          | erase h => exact (h c).elim
          | app r d =>
            by_cases t : Sync f f₂ ∧ Sync g₂ g₁
            · obtain ⟨_,u,w,y⟩ := right ⟨j,pa,qa,d,fun z =>
                e ⟨t.1.app l z.1 j,t.2.app r z.2 d⟩⟩
              exact ⟨_,u,.right s h kx w,.right a hx k y⟩
            obtain ⟨_,u,w,y⟩ := left ⟨l,pf,qf,r,t⟩
            exact ⟨_,u,.left s h kx w,.left a hx k y⟩
      obtain ⟨k',a',w',y'⟩ := outer ⟨low,g,b,high,fun z => e ⟨back z.1,out z.2⟩⟩
      have sum : m = i+(m-i) := by omega
      rw [sum] at h hx
      exact ⟨_,by omega,.run s h kx w',.run a hx k y'⟩

theorem limitedAgreement (l : Approx x y) (p : Red x u) (q : Red y v) (r : Approx v u)
    (h : Limited x u ∨ Limited y v) : Sync x y ∧ Sync v u := by
  apply Classical.byContradiction
  intro e
  have d : Disagree x y u v := ⟨l,p,q,r,e⟩
  rcases h with ⟨n,h⟩|⟨n,h⟩
  · obtain ⟨_,z,k,_⟩ := d.unbounded (n+1)
    exact Nat.not_le_of_gt z (h.2 _ k)
  obtain ⟨_,z,_,k⟩ := d.unbounded (n+1)
  exact Nat.not_le_of_gt z (h.2 _ k)

theorem layerAgreement (l : Approx x y) (p : Red x u) (q : Red y v) (r : Approx v u)
    (h : Layers n x u ∨ Layers n y v) : Sync x y ∧ Sync v u :=
  limitedAgreement l p q r (h.imp (fun a => ⟨_,a.budget⟩) (fun a => ⟨_,a.budget⟩))

theorem layerInterval (p : Red t u) (q : Red t v) (l : Approx v x) (r : Approx x u)
    (h : Layers n t u ∨ Layers n t v) : Sync v x ∧ H v x := by
  have a := (layerAgreement (.refl _ _) p q (approxTrans l r) h).2.interval l r
  exact ⟨a,a.eqH⟩

theorem Layers.trans (p : Layers m t w) (q : Layers n w u) : Layers (m+n) t u := by
  induction p with
  | nil => simpa only [Nat.zero_add]
  | next h _ i =>
    rw [Nat.succ_add]
    exact .next h (i q)

theorem Turn.layer (p : Turn t u) : Layer 0 t u :=
  .hit ⟨p.red,_,_,0,p,.nil _,.nil _,.zero _⟩

theorem Turns.layers (p : Turns m t u) : Layers m t u := by
  induction p with
  | nil => exact .nil _
  | next h _ i => exact .next (.layer h.layer) i

theorem turnInterval (p : Red t u) (q : Red t v) (l : Approx v x) (r : Approx x u)
    (h : Turns m t u ∨ Turns m t v) : H v x := by
  exact (layerInterval p q l r (h.imp Turns.layers Turns.layers)).2

end RangeH.Marks.Clock
