import extension.Paired

/- A finite expansion λk.M k preserves head convergence, also in
   context. We make no identification of these terms in H. -/
namespace RangeH.Marks.Wrap
open Tm Frontier

def eta (x : Tm) := lam (ap (wk x) (v 0))

variable {a b t u x y : Tm} {s r : Env} {xs ys : List Tm}

theorem etaRen (r t) : ren r (eta t) = eta (ren r t) := by
  simp only [eta,ren,ren_wk]
  rfl

theorem etaSub (s t) : sub s (eta t) = eta (sub s t) := by
  simp only [eta,sub,sub_wk]
  rfl

theorem etaApp (t x) : inst (ap (wk t) (v 0)) x = ap t x := by
  rw [inst,sub,show sub (push x v) (wk t) = t from inst_wk _ _]
  rfl

theorem freshArg (b) : inst (ren (inc Nat.succ) b) (v 0) = b := by
  rw [inst,sub_ren]
  have j : (fun i => push (v 0) v (inc Nat.succ i)) = v := by
    funext i; cases i <;> rfl
  rw [j,sub_id]

theorem etaSol (e : Sol t) : Sol (eta t) := by
  obtain ⟨_,p,h⟩ := sol_iff_hnf.mp e
  apply Sol.back _ ((p.mapRen Nat.succ).apL.lam)
  cases h with
  | neu n =>
    have w {x} (l : Neutral x) : Neutral (wk x) := by
      induction l with
      | var => exact .var _
      | app _ i => exact .app i
    exact .under (.app ((w n).eval _))
  | abs k =>
    apply Eval.under
    apply Eval.app
    apply Eval.pop
    rw [freshArg]
    exact k.sol

inductive Expansion : Tm → Tm → Prop where
  | var (i) : Expansion (v i) (v i)
  | abs {t u : Tm} : Expansion t u → Expansion (lam t) (lam u)
  | app {t u a b : Tm} : Expansion t u → Expansion a b → Expansion (ap t a) (ap u b)
  | add {t u : Tm} : Expansion t u → Expansion (eta t) u

theorem Expansion.rename (h : Expansion t u) (r) : Expansion (ren r t) (ren r u) := by
  induction h generalizing r with
  | var => exact .var _
  | abs _ i => exact .abs (i _)
  | app _ _ i j => exact .app (i _) (j _)
  | add _ i => rw [etaRen]; exact .add (i _)

theorem Expansion.subst (h : Expansion t u) (l : ∀ i, Expansion (s i) (r i)) :
    Expansion (sub s t) (sub r u) := by
  induction h generalizing s r with
  | var => exact l _
  | abs _ i =>
    apply Expansion.abs
    apply i
    intro k
    cases k with
    | zero => exact .var _
    | succ => exact (l _).rename _
  | app _ _ i j => exact .app (i l) (j l)
  | add _ i => rw [etaSub]; exact .add (i l)

theorem Expansion.plug (h : Expansion t u) (l : Expansion a b) :
    Expansion (inst t a) (inst u b) := by
  apply h.subst
  intro i
  cases i with
  | zero => exact l
  | succ => exact .var _

private theorem evaluate (p : Eval t xs) (e : Expansion t u) (h : Stack Expansion xs ys) :
    Eval u ys := by
  induction p generalizing u ys with
  | var => cases e; exact .var _ _
  | app _ i =>
    cases e with | app d l =>
    exact .app (i d (.cons l h))
  | pop _ i =>
    cases h with | cons l h =>
    cases e with
    | abs d => exact .pop (i (d.plug l) h)
    | add d =>
      rw [etaApp] at i
      have w := i (.app d l) h
      cases w with | app w => exact w
  | under p i =>
    cases h
    cases e with
    | abs d => exact .under (i d .nil)
    | add d =>
      have a := i (.app (d.rename Nat.succ) (.var 0)) .nil
      exact Sol.pullRen (Sol.left a)

private theorem added (e : Eval t xs) : Eval (eta t) xs := by
  cases xs with
  | nil => exact etaSol e
  | cons =>
    apply Eval.pop
    rw [etaApp]
    exact .app e

private theorem peel (h : Expansion t u)
    (v : ∀ i, u = .v i → Eval (.v i) xs)
    (l : ∀ ⦃b d⦄, u = lam b → Expansion d b → Eval (lam d) xs)
    (a : ∀ ⦃f x g y⦄, u = ap f x → Expansion g f → Expansion y x → Eval (ap g y) xs) :
    Eval t xs := by
  induction h with
  | var => exact v _ rfl
  | abs h => exact l rfl h
  | app h k => exact a rfl h k
  | add _ i => exact added (i v l a)

private theorem expandEval (p : Eval u ys) (e : Expansion t u) (h : Stack Expansion xs ys) :
    Eval t xs := by
  induction p generalizing t xs with
  | var =>
    apply peel e (fun _ _ => .var _ _)
    · intro _ _ d; cases d
    intro _ _ _ _ d; cases d
  | app _ i =>
    apply peel e (fun _ _ => .var _ _)
    · intro _ _ d; cases d
    rintro _ _ _ _ eq g y
    cases eq
    exact .app (i g (.cons y h))
  | pop _ i =>
    cases h with | cons a h =>
    apply peel e (fun _ _ => .var _ _)
    · intro _ _ eq d
      cases eq
      exact .pop (i (d.plug a) h)
    intro _ _ _ _ eq
    cases eq
  | under _ i =>
    cases h
    apply peel e (fun _ _ => .var _ _)
    · intro _ _ eq d
      cases eq
      exact .under (i d .nil)
    intro _ _ _ _ eq
    cases eq

theorem Expansion.live (h : Expansion t u) : Sol t ↔ Sol u :=
  ⟨fun s => evaluate s h .nil,fun s => expandEval s h .nil⟩

end RangeH.Marks.Wrap
