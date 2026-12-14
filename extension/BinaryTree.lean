import extension.FrontierSize

/- A closed term with an infinite binary Böhm tree. Every finite
   unfolding still has a fixed bound on its unfinished components. -/
namespace RangeH.Marks
open Tm Frontier Guard

namespace Tree

def fork (x y : Tm) := ap (ap (v 0) x) y
private def part := ap (v 0) (v 0)
private def dupBody := ap (ap (v 1) part) part
private def generator := lam dupBody
def seed := ap generator generator

end Tree
open Tree

def binaryTree := lam seed

private inductive Stage : Tm → Prop where
  | leaf : Stage seed
  | node {x y} : Stage x → Stage y → Stage (fork x y)

private theorem unchanged {b} (p : Par dupBody b) : b = dupBody := by
  unfold dupBody part at *
  repeat cases ‹Par _ _›
  rfl

private theorem sameGen {b} (p : Par generator b) : b = generator := by
  cases p with
  | lam e => exact congrArg lam (unchanged e)

private theorem Stage.step {a b} (s : Stage a) (p : Par a b) : Stage b := by
  induction s generalizing b with
  | leaf =>
    cases p with
    | ap f x => rw [sameGen f,sameGen x]; exact .leaf
    | beta f x => rw [unchanged f,sameGen x]; exact node leaf leaf
  | node _ _ ih ij =>
    cases p with
    | ap f y =>
      cases f with
      | ap g x => cases g; exact node (ih x) (ij y)

private theorem Stage.size {a} (s : Stage a) : pendingSize a ≤ pendingSize seed := by
  induction s with
  | leaf => exact Nat.le_refl _
  | @node x y _ _ ih ij =>
    have n : Neutral (v 0) := .var _
    rw [fork,pendingSize,if_pos (Neutral.app n),pendingSize,if_pos n,pendingSize]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.zero_le _,ih⟩,ij⟩

theorem treeUnfold :
    Closed binaryTree ∧ Red binaryTree (lam (fork seed seed)) :=
  ⟨by simp [Closed,binaryTree,seed,generator,dupBody,part,Bdd], (Red.beta dupBody generator).lam⟩

/-- Even a single branch can be unfolded to force arbitrarily large
    live size. Thus the earlier size test alone cannot use this cone. -/
theorem treeGrowth (n : Nat) :
    ∃ x, Red binaryTree x ∧ ∀ y, Red x y → n ≤ liveSize y := by
  have step : Red seed (fork seed seed) := Red.beta dupBody generator
  have alive : Sol seed := Sol.back (.app (.app (.var 0 _))) step
  have aux (k) : ∃ x, Red seed x ∧ ∀ y, Red x y → k ≤ liveSize y := by
    induction k with
    | zero => exact ⟨_,.refl _,fun _ _ => Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨x,p,h⟩ := ih
      refine ⟨fork x seed,step.trans ((Red.ap (.refl _) p).ap (.refl _)),?_⟩
      intro y q
      obtain ⟨_,_,rfl,t,_⟩ := splitNeutral (.app (.var 0)) q
      obtain ⟨_,_,rfl,_,w⟩ := splitNeutral (.var 0) t
      have s := Sol.fwd (show Sol (fork x seed) from .app (.app (.var 0 _))) q
      have a := Sol.fwd (show Sol (ap (v 0) x) from .app (.var 0 _)) t
      have := h _ w
      rw [liveSize,if_pos s,liveSize,if_pos a]
      omega
  obtain ⟨x,p,h⟩ := aux n
  refine ⟨_,p.lam,fun y q => ?_⟩
  obtain ⟨_,rfl,t⟩ := splitLam q
  rw [liveSize,if_pos (Sol.fwd (.under (alive.fwd p)) q)]
  exact Nat.le_succ_of_le (h _ t)

theorem treeCriterion {b} (l : Below binaryTree b) (r : Below b binaryTree) :
    H binaryTree b := by
  have closed {x y} (p : Red x y) (h : Stage x) : Stage y := by
    induction p with
    | refl => exact h
    | step s _ ih => exact ih (h.step s)
  apply pendingCriterion l r (.refl _) (pendingSize seed)
  intro x p
  obtain ⟨_,rfl,q⟩ := splitLam p
  exact ⟨_,.refl _,(closed q .leaf).size⟩

end RangeH.Marks
