import extension.Comparison

/- If a term and a reduct are related by Approx, they agree modulo
   structural erasure of unsolvables. Count steps in the head evaluator
   to rule out a change of root at any solvable application. -/
namespace RangeH
open Tm Frontier

variable {a b c : Tm} {xs ys : List Tm} {m n : Nat}

private theorem EvalN.eval (h : EvalN a xs n) : Eval a xs := by
  induction h with
  | var => exact .var _ _
  | app _ ih => exact .app ih
  | pop _ ih => exact .pop ih
  | under _ ih => exact .under ih

private theorem EvalN.unique (h : EvalN a xs n) (k : EvalN a xs m) : n = m := by
  induction h generalizing m with
  | var => cases k; rfl
  | app _ ih => cases k with | app p => exact congrArg Nat.succ (ih p)
  | pop _ ih => cases k with | pop p => exact congrArg Nat.succ (ih p)
  | under _ ih => cases k with | under p => exact congrArg Nat.succ (ih p)

/-- A successful evaluation cannot demand an erased subterm. -/
private theorem EvalN.copy (h : EvalN a xs n) (e : Approx a b) (s : Stack Approx xs ys) :
    EvalN b ys n := by
  induction h generalizing b ys with
  | var i =>
    cases e with
    | var => exact .var _ _
    | erase u _ => exact (u (.var i [])).elim
  | app h ih =>
    cases e with
    | app f x => exact .app (ih f (.cons x s))
    | erase u _ => exact (u (Eval.app h.eval).sol).elim
  | pop h ih =>
    cases e with
    | abs f => cases s with | cons x t => exact .pop (ih (f.plug x) t)
    | erase u _ => exact (u (Eval.pop h.eval).sol).elim
  | under h ih =>
    cases e with
    | abs f => cases s; exact .under (ih f .nil)
    | erase u _ => exact (u (.under h.eval)).elim

/-- No root contraction can occur between applications of equal cost.
    In the second case of splitApp the first such contraction skips
    the application and substitution steps in the evaluator. -/
private theorem EvalN.preserveApp {f x b}
    (h : EvalN (ap f x) [] n) (k : EvalN b [] n)
    (p : Red (ap f x) b) :
    ∃ g y, b = ap g y ∧ Red f g ∧ Red x y := by
  rcases Guard.splitApp p with s | ⟨w,r,t⟩
  · exact s
  obtain ⟨_,l,u⟩ := h.red (r.ap (.refl x))
  obtain ⟨_,v,d⟩ := EvalN.root (b := w) (x := x) (xs := []) u
  obtain ⟨_,j,w⟩ := v.red t
  have := w.unique k
  omega

private theorem EvalN.split {f g x y}
    (h : EvalN (ap f x) [] n) (k : EvalN (ap g y) [] n)
    (p : Red (ap f x) (ap g y)) : Red f g ∧ Red x y := by
  obtain ⟨_,_,e,r,t⟩ := h.preserveApp k p
  cases e; exact ⟨r,t⟩

namespace Marks

private theorem unsTwin (u : ¬ Sol a) (r : Red a b ∨ Red b a) : Twin a b :=
  .erase u (fun _ s => u (r.elim s.back s.fwd))

/-- If the endpoints of a structural comparison lie on one β-reduction
    path, all differences are confined to unsolvable subterms. -/
theorem comparableTwin (e : Approx a b) (r : Red a b ∨ Red b a) : Twin a b := by
  induction e with
  | var => exact .var _
  | erase u _ => exact unsTwin u r
  | abs _ ih =>
    rcases r with r|r
    · obtain ⟨_,eq,p⟩ := Guard.splitLam r
      cases eq; exact .abs (ih (.inl p))
    · obtain ⟨_,eq,p⟩ := Guard.splitLam r
      cases eq; exact .abs (ih (.inr p))
  | @app f g x y p q ih ik =>
    by_cases s : Sol (ap f x)
    · obtain ⟨_,u⟩ := s.toN
      have v := u.copy (.app p q) .nil
      rcases r with r|r
      · obtain ⟨l,t⟩ := u.split v r
        exact .app (ih (.inl l)) (ik (.inl t))
      · obtain ⟨l,t⟩ := v.split u r
        exact .app (ih (.inr l)) (ik (.inr t))
    exact unsTwin s r

theorem forgetTwin (h : Twin a b) : Approx a b := by
  induction h with
  | var => exact .var _
  | app _ _ f x => exact .app f x
  | abs _ f => exact .abs f
  | erase u _ => exact .erase u (by simp)

/-- If a β-path begins and ends with matching live syntax, then it
    preserves that syntax all the way. -/
theorem twinBetween (e : Twin a c) (p : Red a b) (q : Red b c) : Twin a b := by
  induction e generalizing b with
  | var i =>
    have same {u t} (r : Red u t) (h : u = v i) : t = v i := by
      induction r with
      | refl => exact h
      | step s _ ih => subst_vars; cases s; exact ih rfl
    rw [same p rfl]; exact .var _
  | erase u _ => exact unsTwin u (.inl p)
  | abs _ ih =>
    obtain ⟨_,rfl,r⟩ := Guard.splitLam p
    obtain ⟨_,h,t⟩ := Guard.splitLam q
    cases h; exact .abs (ih r t)
  | @app f g x y l r ih ik =>
    by_cases s : Sol (ap f x)
    · obtain ⟨_,u⟩ := s.toN
      have v := u.copy (forgetTwin (.app l r)) .nil
      obtain ⟨_,le,j⟩ := u.red p
      obtain ⟨_,lt,h⟩ := j.red q
      have := h.unique v
      have eq := Nat.le_antisymm le (by omega)
      cases eq
      obtain ⟨_,_,rfl,k,d⟩ := u.preserveApp j p
      obtain ⟨z,a⟩ := j.split v q
      exact .app (ih k z) (ik d a)
    exact unsTwin s (.inl p)

theorem twinInterval (p : Approx a b) (q : Approx b c) (r : Twin a c) :
    Twin a b := by
  induction p generalizing c with
  | var => exact .var _
  | erase u _ => exact .erase u (fun _ s => u (r.flip.sol (q.sol s)))
  | abs p ih =>
    cases r with
    | erase u w => exact .erase u (fun _ s => w rfl (q.sol s))
    | abs r =>
      cases q with
      | erase u _ => exact .erase (fun s => u ((Shape.abs p).sol s)) (fun _ => u)
      | abs q => exact .abs (ih q r)
  | app p t ih ik =>
    cases r with
    | erase u w => exact .erase u (fun _ s => w rfl (q.sol s))
    | app r s =>
      cases q with
      | erase u _ => exact .erase (fun h => u ((Shape.app p t).sol h)) (fun _ => u)
      | app q d => exact .app (ih q r) (ik d s)

/-- Either direction of reduction between the endpoints forces the
    entire structural interval into a single H-class. -/
theorem intervalOfRed (p : Approx a b) (q : Approx b c) (r : Red a c ∨ Red c a) :
    H a b :=
  (twinInterval p q (comparableTwin (approxTrans p q) r)).eqH

end Marks
end RangeH
