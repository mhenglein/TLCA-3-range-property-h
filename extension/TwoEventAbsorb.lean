import extension.TwoEventBody
import extension.Transport

/- A reduction on an open template can be repeated, even though
   its interpretation at a fixed input may admit arbitrary copying.
   The descending sequence takes place before interpretation. -/
namespace RangeH.Marks.Clock.TwoEvent.Absorb
open Tm Frontier

variable {x y z a b t u d m l r : Tm} {s q e : Env}

/-- Every solvable value of a pruning has the original value. -/
def Atom (s : Env) (x : Tm) :=
  ∀ ⦃t⦄, Approx t x → Sol (sub s t) → H (sub s t) (sub s x)

theorem Atom.lower (h : Atom s x) (l : Approx t x) : Atom s t := by
  intro z i v
  exact (h (approxTrans i l) v).trans (h l ((i.mapSub (fun _ => .refl _ _)).sol v)).symm

/-- Transport may change the environment. A variable may be replaced
    by any template with the prescribed value in the new environment. -/
inductive Move : Env → Tm → Env → Tm → Prop where
  | atom {s r : Env} {x y : Tm} : Atom s x → H (sub s x) (sub r y) → Move s x r y
  | bind {s : Env} (b a) : Move (push (sub s a) s) b s (ap (lam b) a)
  | carry {s : Env} {x y : Tm} : Transport x y → Move s x s y
  | change {s r d : Env} (x : Tm) : (∀ i, H (s i) (sub r (d i))) → Move s x r (sub d x)
  | app {s r : Env} {f g a b : Tm} : Move s f r g → Move s a r b → Move s (ap f a) r (ap g b)
  | abs {s r : Env} {b d : Tm} : Move (up s) b (up r) d → Move s (lam b) r (lam d)
  | trans {s q r : Env} {x y z : Tm} : Move s x q y → Move q y r z → Move s x r z

theorem Move.eq (p : Move s x q y) : H (sub s x) (sub q y) := by
  induction p with
  | atom _ h => exact h
  | bind b a =>
    rw [sub,sub,← inst_up]
    exact (H.beta _ _).symm
  | carry h => exact h.eqH.uniform _
  | change _ h => rw [sub_sub]; exact (H.refl _).mapSub h
  | app _ _ i j => exact .app i j
  | abs _ i => exact .abs i
  | trans _ _ i j => exact i.trans j

theorem Move.dead (s q) (h : ¬ Sol x) : Move s x q bot := by
  have k : ¬ Sol (sub s x) := fun d => h (Sol.pull d)
  exact .atom (fun _ i v => (h (i.sol (Sol.pull v))).elim)
    (.uns k (by rw [co.fixed]; exact not_sol_bot))

theorem Move.down (p : Move s x q y) (i : Approx a x) :
    ∃ b, Move s a q b ∧ Approx b y := by
  induction p generalizing a with
  | @atom s q x y d k =>
    by_cases v : Sol (sub s a)
    · exact ⟨_,.atom (d.lower i) ((d i v).trans k),.refl _ _⟩
    exact ⟨_,.atom (d.lower i) (.uns v (by rw [co.fixed]; exact not_sol_bot)),blank _⟩
  | bind b t => exact ⟨_,.bind a t,.app (.abs i) (.refl _ _)⟩
  | carry t =>
    obtain ⟨_,k,g⟩ := t.prune i
    exact ⟨_,.carry g,k⟩
  | change _ h => exact ⟨_,.change _ h,i.mapSub (fun _ => .refl _ _)⟩
  | app _ _ j k =>
    cases i with
    | erase d =>
      exact ⟨_,.dead _ _ d,blank _⟩
    | app l r =>
      obtain ⟨_,g,h⟩ := j l
      obtain ⟨_,v,w⟩ := k r
      exact ⟨_,.app g v,.app h w⟩
  | abs _ j =>
    cases i with
    | erase d =>
      exact ⟨_,.dead _ _ d,blank _⟩
    | abs i =>
      obtain ⟨_,g,h⟩ := j i
      exact ⟨_,.abs g,.abs h⟩
  | trans _ _ j k =>
    obtain ⟨_,g,h⟩ := j i
    obtain ⟨_,v,w⟩ := k h
    exact ⟨_,g.trans v,w⟩

theorem Move.squeeze (p : Move s b s a) (i : Approx a m) (j : Approx m b) :
    H (sub s b) (sub s m) := by
  suffices ∀ n x y z, liveSize z ≤ n → Move s z s x → Approx x y → Approx y z →
      H (sub s z) (sub s y) from this _ a m b (Nat.le_refl _) p i j
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y z bound h l r
    rcases liveCompare r with k|⟨_,v⟩
    · obtain ⟨u,e,t⟩ := h.down r
      have w := ih _ (Nat.lt_of_lt_of_le k bound) u x y (Nat.le_refl _) e t l
      exact h.eq.trans w.symm
    exact v.eqH.symm.uniform s

/-- A simultaneous system of fixed points. There is no restriction
    on how often a variable is used, or on the witnesses of H. -/
theorem fixed {d : Env} (k : ∀ i, H (s i) (sub s (d i)))
    (p : Transport (sub d b) a) (i : Approx a m) (j : Approx m b) :
    H (sub s b) (sub s m) :=
  ((Move.change b k).trans (.carry p)).squeeze i j

def set (d : Tm) := push d (fun j => v (j+1))

theorem single (k : H u (inst d u)) (p : Red (sub (set d) b) a)
    (i : Approx a m) (j : Approx m b) : H (inst b u) (inst m u) := by
  apply fixed (s := push u v) (d := set d) _ (.red p) i j
  intro i
  cases i with
  | zero => exact k
  | succ => exact .refl _

theorem insert (k : H u (inst d u)) (l : Approx d t) (r : Approx t x)
    (absorb : Red (sub (set x) b) b) : H (inst b u) (inst b (inst t u)) := by
  obtain ⟨ss,h⟩ := redPlan absorb
  have low : Approx (sub (set d) b) (sub (set t) b) :=
    (Shape.refl _ _).mapSub (by intro i; cases i; exact l; exact .var _)
  have high : Approx (sub (set t) b) (sub (set x) b) :=
    (Shape.refl _ _).mapSub (by intro i; cases i; exact r; exact .var _)
  have top := planApprox ss high
  rw [h] at top
  have e := single k (planRed ss _) (planApprox ss low) top
  have eq := (planRed ss (sub (set t) b)).eqH.uniform (push u v)
  rw [sub_sub] at eq
  have g : (fun i => sub (push u v) (set t i)) = push (inst t u) v := by
    funext i
    cases i <;> rfl
  rw [g] at eq
  exact e.trans eq.symm

end RangeH.Marks.Clock.TwoEvent.Absorb
