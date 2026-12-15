import extension.TwoEventStream

/- At bounded argument depth a monotone diagram of ordinary
   reductions stabilizes on all live positions. -/
namespace RangeH.Marks.Clock.TwoEvent.Track
open Tm Frontier Words

structure Diagram (x y : Nat → Tm) : Prop where
  shape : ∀ i, Approx (x i) (y i)
  reduce : ∀ i j, i ≤ j → Red (x i) (x j)
  cross : ∀ i j, i < j → Red (x i) (y j)

variable {x y : Nat → Tm} {k n : Nat}

theorem diagram (s : ∀ i, Approx (x i) (y i))
    (r : ∀ i, Red (x i) (x (i+1))) (q : ∀ i, Red (x i) (y (i+1))) : Diagram x y := by
  have f (i j) (l : i ≤ j) : Red (x i) (x j) := by
    induction l with
    | refl => exact .refl _
    | step _ t => exact t.trans (r _)
  refine ⟨s,f,?_⟩
  intro i j e
  cases j with
  | zero => omega
  | succ j => exact (f i j (by omega)).trans (q j)

def drop (x : Nat → Tm) (n : Nat) := fun i => x (n+i)

theorem Diagram.dropAt (d : Diagram x y) (n : Nat) : Diagram (drop x n) (drop y n) :=
  ⟨fun _ => d.shape _,fun _ _ e => d.reduce _ _ (Nat.add_le_add_left e _),
    fun _ _ e => d.cross _ _ (Nat.add_lt_add_left e _)⟩

structure Steady (x y : Nat → Tm) : Prop extends Diagram x y where
  live : ∀ i, Sol (x i)
  same : ∀ i j, i ≤ j → Separate Red (x i) (x j)
  other : ∀ i j, i < j → Separate Red (x i) (y j)

theorem Diagram.settle (d : Diagram x y) (s : Sol (x 0)) :
    ∃ n, Steady (drop x n) (drop y n) := by
  have l i := s.fwd (d.reduce 0 i (Nat.zero_le _))
  obtain ⟨m,t,e⟩ := completeExists s
  let P (k) := ∃ i t, Complete k (x i) t
  obtain ⟨k,⟨n,u,f⟩,b⟩ := Minimum.chooseNat id P (a := m) ⟨0,t,e⟩
  have same (i) : ∃ a, Complete k (x (n+i)) a := by
    obtain ⟨j,a,h⟩ := completeExists (l (n+i))
    have h₁ := (f.project (l n) (d.reduce n (n+i) (by omega)) h).2.1
    have h₂ : k ≤ j := b _ ⟨n+i,a,h⟩
    exact ⟨a,by rwa [Nat.le_antisymm h₂ h₁]⟩
  refine ⟨n,d.dropAt n,fun _ => l _,?_,?_⟩
  · intro i j g
    obtain ⟨_,r⟩ := same i
    obtain ⟨_,w⟩ := same j
    exact (r.project (l _) (d.reduce _ _ (Nat.add_le_add_left g _)) w).2.2 rfl
  intro i j g
  obtain ⟨_,r⟩ := same i
  obtain ⟨_,w⟩ := same j
  obtain ⟨_,_,t⟩ := completeExists ((d.shape (n+j)).sol (l _))
  exact (r.project (l _) (d.cross _ _ (Nat.add_lt_add_left g _)) t).2.2
    (w.transport t (d.shape _) (l _)).1

def headChild : Tm → Tm
  | lam b => b
  | ap f _ => f
  | t => t

def argChild : Tm → Tm
  | ap _ a => a
  | t => t

private theorem lamStep {t u : Tm} (a : t = lam (headChild t)) (p : Red t u) :
    u = lam (headChild u) ∧ Red (headChild t) (headChild u) := by
  rw [a] at p
  obtain ⟨_,rfl,i⟩ := Guard.splitLam p
  exact ⟨rfl,i⟩

theorem Steady.binder (s : Steady x y) {t} (l : x 0 = lam t) :
    (∀ i, x i = lam (headChild (x i)) ∧ y i = lam (headChild (y i))) ∧
    Diagram (headChild ∘ x) (headChild ∘ y) := by
  have a (i) : x i = lam (headChild (x i)) :=
    (lamStep (t := x 0) (by rw [l]; rfl) (s.reduce 0 i (Nat.zero_le _))).1
  have b (i) : y i = lam (headChild (y i)) ∧ Approx (headChild (x i)) (headChild (y i)) := by
    have h := s.shape i
    rw [a i] at h
    generalize y i = u at h ⊢
    cases h with
    | erase d => exact (d ((a i) ▸ s.live i)).elim
    | abs h => exact ⟨rfl,h⟩
  exact ⟨fun i => ⟨a i,(b i).1⟩,fun i => (b i).2,
    fun i j e => (lamStep (a i) (s.reduce i j e)).2,
    fun i j e => (lamStep (a i) (s.cross i j e)).2⟩

def IsApp (t : Tm) := t = ap (headChild t) (argChild t)

private theorem appStep {t u : Tm} (a : IsApp t) (p : Separate Red t u) :
    IsApp u ∧ Red (headChild t) (headChild u) ∧ Red (argChild t) (argChild u) := by
  obtain ⟨_,_,rfl,i,j⟩ := p a
  exact ⟨rfl,i,j⟩

theorem Steady.application (s : Steady x y) {f a} (l : x 0 = ap f a) :
    (∀ i, IsApp (x i) ∧ IsApp (y i)) ∧
    Diagram (headChild ∘ x) (headChild ∘ y) ∧ Diagram (argChild ∘ x) (argChild ∘ y) := by
  have b (i) : IsApp (x i) :=
    (appStep (t := x 0) (by rw [l]; rfl) (s.same 0 i (Nat.zero_le _))).1
  have c (i) : IsApp (y i) ∧ Approx (headChild (x i)) (headChild (y i)) ∧
      Approx (argChild (x i)) (argChild (y i)) := by
    have h := s.shape i
    have v := s.live i
    have e := b i
    unfold IsApp at e
    rw [e] at h v
    generalize y i = u at h ⊢
    cases h with
    | erase d => exact (d v).elim
    | app j k => exact ⟨rfl,j,k⟩
  exact ⟨fun i => ⟨b i,(c i).1⟩,
    ⟨fun i => (c i).2.1,fun i j e => (appStep (b i) (s.same i j e)).2.1,
      fun i j e => (appStep (b i) (s.other i j e)).2.1⟩,
    ⟨fun i => (c i).2.2,fun i j e => (appStep (b i) (s.same i j e)).2.2,
      fun i j e => (appStep (b i) (s.other i j e)).2.2⟩⟩

/-- Eventually all live leaves at fewer than k argument edges agree. -/
def Stable (k : Nat) (x y : Nat → Tm) :=
  ∃ a, ∀ i, a ≤ i → ∀ p, List.count true p < k → Live (y i) p → Live (x i) p

private theorem later (n) (h : Stable k (drop x n) (drop y n)) : Stable k x y := by
  obtain ⟨a,h⟩ := h
  refine ⟨n+a,fun i e => ?_⟩
  have g := h (i-n) (by omega)
  simp only [drop,Nat.add_sub_of_le (show n ≤ i by omega)] at g
  exact g

private theorem under {t} (s : Steady x y) (l : x 0 = lam t)
    (h : Stable k (headChild ∘ x) (headChild ∘ y)) : Stable k x y := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,fun i e p m v => ?_⟩
  obtain ⟨b,d⟩ := (s.binder l).1 i
  rw [b]
  rw [d] at v
  cases v with
  | under v => exact .under (h i e _ (by simpa using m) v)

private theorem branches {f a} (s : Steady x y) (l : x 0 = ap f a)
    (h : Stable (k+1) (headChild ∘ x) (headChild ∘ y))
    (v : Stable k (argChild ∘ x) (argChild ∘ y)) : Stable (k+1) x y := by
  obtain ⟨b,h⟩ := h
  obtain ⟨c,v⟩ := v
  refine ⟨b+c,fun i e p m w => ?_⟩
  obtain ⟨f,g⟩ := (s.application l).1 i
  unfold IsApp at f g
  have u := s.live i
  rw [f] at u ⊢
  rw [g] at w
  cases w with
  | left _ w => exact .left u (h i (by omega) _ (by simpa using m) w)
  | right _ w => exact .right u (v i (by omega) _ (by simpa using m) w)

private theorem easy (d : Diagram x y) (s : ¬ Sol (x 0)) : Stable k x y := by
  exact ⟨1,fun i e _ _ v => (s (v.sol.back (d.cross 0 i e))).elim⟩

private def Small (n : Nat) (t : Tm) :=
  ∃ σ xs j, j ≤ n ∧ EvalN (sub σ t) xs j

private theorem reduceSmall {a b} (p : Red a b) (h : Small n a) : Small n b := by
  obtain ⟨σ,xs,j,l,t⟩ := h
  obtain ⟨_,m,w⟩ := t.red (p.mapSub (s := σ) (fun _ => .refl _))
  exact ⟨_,_,_,Nat.le_trans m l,w⟩

private theorem smallerLam {b} (h : Small n (lam b)) : ∃ m, m < n ∧ Small m b := by
  obtain ⟨σ,xs,j,l,t⟩ := h
  rw [sub] at t
  cases t with
  | under a => exact ⟨_,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) l,_,_,_,Nat.le_refl _,a⟩
  | pop a =>
    rw [inst_up] at a
    exact ⟨_,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) l,_,_,_,Nat.le_refl _,a⟩

private theorem smallerApp {f a} (h : Small n (ap f a)) : ∃ m, m < n ∧ Small m f := by
  obtain ⟨σ,xs,j,l,t⟩ := h
  rw [sub] at t
  cases t with
  | app a => exact ⟨_,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) l,_,_,_,Nat.le_refl _,a⟩

theorem Diagram.stabilizes (d : Diagram x y) (k : Nat) : Stable k x y := by
  induction k generalizing x y with
  | zero => exact ⟨0,fun _ _ _ m => (Nat.not_lt_zero _ m).elim⟩
  | succ k outer =>
    by_cases h : Sol (x 0)
    · obtain ⟨n,t⟩ := h.toN
      have a : Small n (x 0) := ⟨v,[],n,Nat.le_refl _,by rwa [sub_id]⟩
      clear t
      induction n using Nat.strongRecOn generalizing x y with
      | ind n inner =>
        obtain ⟨N,s⟩ := d.settle h
        apply later N
        have m := reduceSmall (d.reduce _ (N+0) (Nat.zero_le _)) a
        change Small n (drop x N 0) at m
        generalize drop x N = u at s m ⊢
        generalize drop y N = v at s ⊢
        have l := s.live 0
        cases e : u 0 with
        | v j =>
          refine ⟨1,fun i g p _ w => ?_⟩
          have a := s.reduce 0 i (Nat.zero_le _)
          have b := s.cross 0 i g
          rw [e] at a b
          rw [Rule.variableFixed a]
          rwa [Rule.variableFixed b] at w
        | lam b =>
          rw [e] at l m
          obtain ⟨j,o,q⟩ := smallerLam m
          cases l with
          | under l =>
            apply under s e
            apply inner j o (s.binder e).2
            · simpa [Function.comp_def,e,headChild] using l
            simpa [Function.comp_def,e,headChild] using q
        | ap f a =>
          rw [e] at l m
          obtain ⟨j,o,q⟩ := smallerApp m
          obtain ⟨_,u',v'⟩ := s.application e
          refine branches s e (inner j o u' ?_ ?_) (outer v')
          · simpa [Function.comp_def,e,headChild] using l.left
          simpa [Function.comp_def,e,headChild] using q
    exact easy d h

end RangeH.Marks.Clock.TwoEvent.Track
