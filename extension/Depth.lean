import extension.Slide

/- Ignore neutral spines and permitted redexes returning a lambda.
   In the latter case the common reduct distinguishes whether the
   root has been contracted. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard
namespace Rule

variable {g h i : Rule} {a b d t u x y z f w : Tm} {m n : Nat}

inductive Free (g : Rule) : Tm → Tm → Prop where
  | neu {f : Tm} (x : Tm) : Neutral f → Free g f x
  | hit {b x d : Tm} : g.use b x → inst b x = lam d → Free g (lam b) x

theorem Free.step (e : g.Free f x) (p : Par f a) (q : Par x y) : g.Free a y := by
  cases e with
  | neu _ h => exact .neu _ (h.par p)
  | hit u eq =>
    cases p with | @lam b d p =>
    have r := p.mapSub (s := push x v) (r := push y v)
      (fun n => by cases n with | zero => exact q | succ => exact .var _)
    unfold inst at eq
    rw [eq] at r
    generalize h : sub (push y v) d = t at r
    cases r with | lam _ =>
    exact .hit (g.step u p q) h

theorem Free.prune (k : g.Down) (e : g.Free f x) (p : Approx a f) (q : Approx y x)
    (s : Sol (ap a y)) : g.Free a y := by
  cases e with
  | neu _ h =>
    have aux {a f} (h : Neutral f) (p : Approx a f) (s : Sol a) : Neutral a := by
      induction h generalizing a with
      | var => cases p with
        | var => exact .var _
        | erase u => exact (u s).elim
      | app _ i => cases p with
        | app l => exact .app (i l s.left)
        | erase u => exact (u s).elim
    exact .neu _ (aux h p s.left)
  | hit u eq =>
    cases p with
    | erase l => exact (l s.left).elim
    | @abs a b p =>
      have r := p.plug q
      rw [eq] at r
      generalize h : inst a y = u' at r
      cases r with
      | erase w => exact (w (h ▸ s.fwd (Red.beta a y))).elim
      | abs => exact .hit (k p q s u) h

open Classical in
noncomputable def depth (g : Rule) : Tm → Nat
  | .v _ => 0
  | .lam b => g.depth b
  | .ap f x => if Sol (ap f x) then
      max (g.depth f) (g.depth x) + (if g.Free f x then 0 else 1) else 0

theorem depthZero (g : Rule) (h : ¬ Sol x) : g.depth x = 0 := by
  induction x with
  | v => rfl
  | lam _ i => exact i fun s => h (.under s)
  | ap => rw [depth,if_neg h]

theorem depthApp (s : Sol (ap f x)) (e : ¬ g.Free f x) :
    g.depth (ap f x) = max (g.depth f) (g.depth x) + 1 := by
  rw [depth,if_pos s,if_neg e]

theorem depthFree (s : Sol (ap f x)) (e : g.Free f x) :
    g.depth (ap f x) = max (g.depth f) (g.depth x) := by
  rw [depth,if_pos s,if_pos e,Nat.add_zero]

theorem depthNeu (g : Rule) (a : Tm) (h : Neutral f) :
    g.depth (ap f a) = max (g.depth f) (g.depth a) :=
  depthFree ((Neutral.app h).eval []) (.neu _ h)

theorem depthMono (k : g.Down) (l : Approx x y) : g.depth x ≤ g.depth y := by
  induction l with
  | var => exact Nat.le_refl _
  | erase e => rw [depthZero _ e]; omega
  | abs _ i => exact i
  | @app f a x y p q i j =>
    by_cases s : Sol (ap f x)
    · have t := (Shape.app p q).sol s
      by_cases c : g.Free a y
      · rw [depthFree t c,depthFree s (c.prune k p q s)]; omega
      rw [depthApp t c,depth,if_pos s]
      split <;> omega
    rw [depthZero _ s]; omega

private theorem underApp (p : Par f b) (q : Par x y)
    (a : g.depth b ≤ g.depth f) (d : g.depth y ≤ g.depth x) :
    g.depth (ap b y) ≤ g.depth (ap f x) := by
  by_cases s : Sol (ap b y)
  · have t := s.back (p.red.ap q.red)
    by_cases k : g.Free f x
    · rw [depthFree t k,depthFree s (k.step p q)]; omega
    rw [depthApp t k,depth,if_pos s]
    split <;> omega
  rw [depthZero _ s]; omega

def Bounded (g : Rule) :=
  ∀ ⦃b x⦄, g.use b x → g.depth (inst b x) ≤ max (g.depth b) (g.depth x)

theorem Dev.bound (p : g.Dev x t) (k : g.Bounded) : g.depth t ≤ g.depth x := by
  induction p with
  | var => exact Nat.le_refl _
  | abs _ i => exact i
  | app p q i j => exact underApp p.par q.par i j
  | @beta b d x y e p q i j =>
    by_cases s : Sol (ap (lam b) x)
    · have := k (g.step e p.par q.par)
      rw [depth,if_pos s,depth]; omega
    rw [depthZero _ (fun h => s (h.back (Par.beta p.par q.par).red))]; omega

theorem Path.bound (p : g.Path x t) (k : g.Bounded) : g.depth t ≤ g.depth x := by
  induction p with
  | nil => exact Nat.le_refl _
  | next h _ i => exact Nat.le_trans i (h.bound k)

/-- An unchanged or increased charge above both children is possible
    only if the final application still has a charge of its own. -/
theorem Path.remaining (p : g.Path (ap f x) t) (k : g.Bounded) :
    g.depth t ≤ max (g.depth f) (g.depth x) ∨
    ∃ a y, t = ap a y ∧ ¬ g.Free a y ∧
      g.depth a ≤ g.depth f ∧ g.depth y ≤ g.depth x := by
  rcases p.split with ⟨a,y,rfl,i,j⟩|⟨d,y,i,j,s,r⟩
  · have u := i.bound k
    have v := j.bound k
    by_cases l : g.Free a y
    · left
      by_cases w : Sol (ap a y)
      · rw [depthFree w l]; omega
      rw [depthZero _ w]; omega
    exact .inr ⟨_,_,rfl,l,u,v⟩
  left
  have u : g.depth d ≤ g.depth f := i.bound k
  have v := j.bound k
  have a := r.bound k
  have b := k s
  omega

end Rule

end RangeH.Marks.Clock
