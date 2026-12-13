import RangeH.Statement

/- Compare the head-form presentation of ℋ with applicative solvability
as in Polonsky, thesis §6.2. All the solving arguments here are closed. -/
namespace RangeH
open Tm

def bindAll : Nat → Tm → Tm
  | 0, t => t
  | n+1, t => lam (bindAll n t)

theorem bindBdd {t : Tm} {m n : Nat} (h : Bdd (m+n) t) : Bdd m (bindAll n t) := by
  induction n generalizing m with
  | zero => exact h
  | succ n ih =>
    apply ih (m := m+1)
    rw [show m+1+n = m+(n+1) by omega]
    exact h

theorem bindSol (t n) : Sol (bindAll n t) ↔ Sol t := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    change Sol (lam (bindAll n t)) ↔ Sol t
    constructor
    · intro h; cases h with | under b => exact ih.mp b
    · exact fun h => .under (ih.mpr h)

/-- β-convertibility by finite zigzags. -/
inductive Conv : Tm → Tm → Prop where
  | beta {x y} : BetaStar x y → Conv x y
  | symm {x y} : Conv x y → Conv y x
  | trans {x y z} : Conv x y → Conv y z → Conv x z

theorem Conv.sol {x y} (h : Conv x y) : Sol x ↔ Sol y := by
  induction h with
  | beta p => exact (red_iff_beta.mpr p).eqH.eqSol
  | symm _ ih => exact ih.symm
  | trans _ _ h g => exact h.trans g

def Solves (t : Tm) := ∃ xs : List Tm, (∀ a ∈ xs, Closed a) ∧ Conv (spine t xs) ident

theorem Solves.sol {t} (h : Solves t) : Sol t := by
  obtain ⟨xs,cl,c⟩ := h
  have k := c.sol.mpr sol_ident
  clear c cl
  induction xs generalizing t with
  | nil => exact k
  | cons _ _ ih => exact (ih k).left

theorem padStep (n x) : Red (ap (pad (n+1)) x) (pad n) := by
  have k := Red.beta (pad n) x
  rw [inst,(padClosed n).fixed] at k
  exact k

theorem padToI (n) : Red (spine (pad n) (List.replicate n ident)) ident := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [List.replicate_succ,spine_cons]
    exact ((padStep n ident).spineArg _).trans ih

theorem Neutral.discard {t} (h : Neutral t) {k} (hk : weight t ≤ k) :
    ∃ r, k < r + weight t ∧ Red (sub (fun _ => pad k) t) (pad r) := by
  induction h with
  | var => exact ⟨k,by simp [weight],.refl _⟩
  | app _ ih =>
    simp only [weight] at hk ⊢
    obtain ⟨r,hr,p⟩ := ih (by omega)
    cases r with
    | zero => omega
    | succ r => exact ⟨r,by omega,(p.ap (.refl _)).trans (padStep r _)⟩

theorem Hnf.solve {t} (h : Hnf t) {k} (hk : weight t ≤ k) :
    ∃ xs, (∀ a ∈ xs, Closed a) ∧ Red (spine (sub (fun _ => pad k) t) xs) ident := by
  induction h with
  | neu h =>
    obtain ⟨r,_,p⟩ := h.discard hk
    refine ⟨List.replicate r ident,?_,(p.spineArg _).trans (padToI r)⟩
    intro a ha
    have e := (List.mem_replicate.mp ha).2
    simpa [e] using ci
  | @abs b _ ih =>
    rw [weight] at hk
    obtain ⟨xs,c,p⟩ := ih (by omega)
    refine ⟨pad k :: xs,?_,?_⟩
    · intro a m
      rcases List.mem_cons.mp m with rfl|m
      · exact padClosed _
      · exact c _ m
    · have r := Red.beta (sub (up (fun _ => pad k)) b) (pad k)
      have e : push (pad k) (fun _ => pad k) = (fun _ => pad k) := by
        funext i; cases i <;> rfl
      rw [inst_up,e] at r
      exact (r.spineArg xs).trans p

theorem closedSolves {t} (c : Closed t) (h : Sol t) : Solves t := by
  obtain ⟨u,r,g⟩ := sol_iff_hnf.mp h
  obtain ⟨xs,hx,q⟩ := g.solve (Nat.le_refl _)
  rw [Closed.fixed (r.bdd c)] at q
  exact ⟨xs,hx,.beta (red_iff_beta.mp ((r.spineArg xs).trans q))⟩

/-- Any number of enclosing binders sufficient to close the term works.
This also covers unsolvable equations under additional binders. -/
theorem wadsworth {t n} (c : Bdd n t) : Sol t ↔ Solves (bindAll n t) := by
  have d : Closed (bindAll n t) := bindBdd (m := 0) (by simpa using c)
  exact ⟨fun h => closedSolves d ((bindSol t n).mpr h),
         fun h => (bindSol t n).mp h.sol⟩

end RangeH
