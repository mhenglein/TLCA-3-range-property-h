import extension.Depth

/- A restriction on just one of the two reductions is enough. For
   positive charge use the length of a complete run. For zero charge
   descend through the syntax of the common target. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard
namespace Rule

variable {g h i : Rule} {x y a b f d t u v z : Tm} {n m : Nat}

theorem Span.remaining (p : Span g h (ap a x) (ap f y) z) (s : Sol (ap a x))
    (k : i.Down) (w : i.Bounded) (l : g = i ∨ h = i) :
    i.depth z ≤ max (i.depth f) (i.depth y) ∨
    ∃ b t, z = ap b t ∧ ¬ i.Free b t ∧
      i.depth b ≤ i.depth f ∧ i.depth t ≤ i.depth y := by
  rcases l with rfl | rfl
  · obtain ⟨e,d,_⟩ := p
    cases e with
    | erase e => exact (e s).elim
    | app a b =>
      have m := depthMono k a
      have n := depthMono k b
      rcases d.remaining w with t|⟨_,_,rfl,v,h,j⟩
      · exact .inl (by omega)
      exact .inr ⟨_,_,rfl,v,by omega,by omega⟩
  exact p.2.2.remaining w

private theorem charged (k : i.Down) (w : i.Bounded) (l : g = i ∨ h = i) (d : h.Down)
    (small : ∀ y, i.depth y < n → ¬ Problem g h y)
    (p : Problem g h (ap f y)) (cost : i.depth (ap f y) = n)
    (pay : ¬ i.Free f y) (run : Complete m (ap f y) t) : False := by
  induction m using Nat.strongRecOn generalizing f y t with
  | ind m ih =>
    obtain ⟨x,z,r⟩ := p
    have s := r.live
    have a := r.1.live.mp s
    have b := depthApp a pay
    have adv := r.slide d
    obtain ⟨⟨e,j,q⟩,ne⟩ := r
    obtain ⟨_,_,left⟩ := completeExists s
    obtain ⟨eq,_,_⟩ := left.transport run e s
    rw [eq] at left
    obtain ⟨m',_,finish⟩ := completeExists (a.fwd q.red)
    have le := (run.project a q.red finish).2.1
    cases e with
    | erase v => exact (v s).elim
    | app ef ex =>
      by_cases eq : m = m'
      · subst m'
        obtain ⟨_,_,rfl,pf,px⟩ := j.separate s left finish
        obtain ⟨_,_,eq,qf,qx⟩ := q.separate a run finish
        cases eq
        apply ne
        have ff : i.depth f < n := by omega
        have fx : i.depth y < n := by omega
        refine Sync.app ?_ ef ?_ ex
        · exact Classical.byContradiction fun e => small _ ff ⟨_,_,⟨ef,pf,qf⟩,e⟩
        exact Classical.byContradiction fun e => small _ fx ⟨_,_,⟨ex,px,qx⟩,e⟩
      rcases Span.remaining ⟨.app ef ex,j,q⟩ s k w l with e|⟨u,v,rfl,pay',uf,vy⟩
      · exact small _ (by omega) adv
      have cost' := depthApp (a.fwd q.red) pay'
      by_cases t : i.depth (ap u v) < n
      · exact small _ t adv
      exact ih m' (by omega) adv (by omega) pay' finish

theorem Path.unpaid (p : g.Path (ap a x) z) (f : i.Free a x) :
    (∃ b y, z = ap b y ∧ g.Path a b ∧ g.Path x y) ∨
    (∃ b y w, a = lam b ∧ inst b x = lam y ∧ z = lam w ∧ g.Path y w) := by
  rcases p.split with l|⟨d,y,q,r,_,v⟩
  · exact .inl l
  cases f with
  | neu _ n =>
    have carry {a b} (p : Red a b) (h : Neutral a) : Neutral b := by
      induction p with
      | refl => exact h
      | step e _ i => exact i (h.par e)
    cases carry q.red n
  | hit _ e =>
    have z' := (q.atLam.plug r).trans v
    rw [e] at z'
    obtain ⟨_,rfl,l⟩ := z'.under
    exact .inr ⟨_,_,_,rfl,e,rfl,l⟩

theorem solve (k : i.Down) (w : i.Bounded) (l : g = i ∨ h = i) (d : h.Down) :
    ∀ y, ¬ Problem g h y := by
  suffices ∀ n y, i.depth y = n → ¬ Problem g h y from fun y => this _ y rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n outer =>
    have small (y) (lt : i.depth y < n) := outer _ lt y rfl
    suffices aux : ∀ z x y, i.depth y ≤ n → Span g h x y z → Sync x y by
      rintro y cost ⟨x,z,p,ne⟩
      exact ne (aux z x y (by omega) p)
    intro z
    generalize m' : weight z = m
    induction m using Nat.strongRecOn generalizing z with
    | ind m ih =>
      have below {z x y} (lt : weight z < m) (b : i.depth y ≤ n) (p : Span g h x y z) :=
        ih _ lt z rfl x y b p
      intro x y cost p
      apply Classical.byContradiction
      intro ne
      have s := (show Fails g h x y z from ⟨p,ne⟩).live
      have a := p.live.mp s
      obtain ⟨e,r,q⟩ := p
      cases e with
      | erase v => exact (v s).elim
      | var => exact ne (.refl _)
      | abs e =>
        obtain ⟨_,rfl,v⟩ := q.under
        rw [weight] at m'
        rw [depth] at cost
        exact ne ((below (by omega) cost ⟨e,r.atLam,v⟩).abs e)
      | @app b f x y ef ex =>
        by_cases c : i.Free f y
        · have low := c.prune k ef ex s
          rcases q.unpaid c with ⟨_,_,rfl,lf,lx⟩|⟨_,_,_,rfl,eq,rfl,p⟩
          · rcases r.unpaid low with ⟨_,_,eq,pf,px⟩|⟨_,_,_,_,_,eq,_⟩
            · cases eq
              rw [weight] at m'
              rw [depthFree a c] at cost
              apply ne
              refine Sync.app ?_ ef ?_ ex
              · exact below (by omega) (by omega) ⟨ef,pf,lf⟩
              exact below (by omega) (by omega) ⟨ex,px,lx⟩
            cases eq
          rcases r.unpaid low with ⟨_,_,q,_⟩|⟨_,_,_,rfl,eq',h',v⟩
          · cases q
          cases h'
          cases ef with
          | erase t => exact (t s.left).elim
          | abs u =>
            have pair := Paired.beta (pairRefl u) (pairRefl ex)
            apply ne
            apply pair.sync.mpr
            rw [eq,eq']
            have apx := u.plug ex
            rw [eq,eq'] at apx
            have bound := depthFree a c
            cases c with
            | neu _ t => cases t
            | hit e _ =>
              have l := w e
              rw [eq,depth] at l
              rw [depth] at bound
              rw [weight] at m'
              cases apx with
              | erase bad => exact (bad (eq' ▸ s.fwd (Red.beta _ _))).elim
              | abs j =>
                exact (below (by omega) (by omega) ⟨j,v,p⟩).abs j
        have pr : Problem g h (ap f y) := ⟨_,_,⟨.app ef ex,r,q⟩,ne⟩
        obtain ⟨_,_,m⟩ := completeExists a
        by_cases t : i.depth (ap f y) < n
        · exact small _ t pr
        exact charged k w l d small pr (by omega) c m

theorem agree (k : i.Down) (w : i.Bounded) (l : g = i ∨ h = i) (d : h.Down)
    (e : Approx x y) (p : g.Path x t) (q : h.Path y u) (r : Approx u t) :
    Sync x y ∧ Sync u t :=
  Classical.byContradiction fun a => solve k w l d _ (close e p q r d a)

theorem either (k : g.Down) (w : g.Bounded) (e : Approx x y) (p : Red x t)
    (q : Red y u) (r : Approx u t) (o : g.Path x t ∨ g.Path y u) :
    Sync x y ∧ Sync u t := by
  rcases o with h|h
  · exact agree k w (.inl rfl) anyDown e h (unrestricted q) r
  exact agree k w (.inr rfl) k e (unrestricted p) h r

end Rule

end RangeH.Marks.Clock
