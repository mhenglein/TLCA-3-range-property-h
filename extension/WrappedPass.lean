import extension.WrappedComparison
import extension.Register

/- Complete development discards every redundant outer wrapper.
   It also commutes exactly with decoding, away from the initial
   encoding as well as at the start. -/
namespace RangeH.Marks.Wrap
open Tm Frontier

variable {x y z t u b a f g : Tm} {k : Bool}

theorem passLam (b) : pass (eta (lam b)) = pass (lam b) := by
  change lam (inst (pass (ren (inc Nat.succ) b)) (v 0)) = lam (pass b)
  rw [Register.passRen,freshArg]

theorem passOther (h : ¬ Boxed t) : pass (eta t) = eta (pass t) := by
  have e := congrArg (fun x => lam (ap x (v 0))) (Register.passRen t Nat.succ)
  cases t with
  | v | ap => exact e
  | lam => exact (h ⟨_,rfl⟩).elim

private theorem boxCases (x) : Boxed x ∨ ¬ Boxed x := by
  cases x with
  | lam => exact .inl ⟨_,rfl⟩
  | v | ap => right; rintro ⟨_,e⟩; cases e

theorem passApply (t a) : pass (ap (eta t) a) = pass (ap t a) := by
  rcases boxCases t with h|h
  · obtain ⟨b,rfl⟩ := h
    exact congrArg (fun x => inst x (pass a)) (lam.inj (passLam b))
  have eq := congrArg (fun x => inst x (pass a)) (lam.inj (passOther h))
  rw [etaApp] at eq
  cases t with
  | v | ap => exact eq
  | lam => exact (h ⟨_,rfl⟩).elim

theorem Boxed.pass (e : Boxed t) : Boxed (pass t) :=
  e.par (Par.complete_refl _)

private theorem develops (e : Rep t x) : Rep (pass t) (pass x) ∧
    ∀ ⦃a y⦄, Boxed a → Rep (pass a) (pass y) → Rep (pass (ap t a)) (pass (ap x y)) := by
  induction e with
  | var => exact ⟨.var _,fun _ _ w p => .app (.var _) w.pass p⟩
  | app _ h _ i j =>
    exact ⟨i.2 h j.1,fun _ _ w p => .app (i.2 h j.1) w.pass p⟩
  | abs h _ i => exact ⟨.abs h.pass i.1,fun _ _ _ p => i.1.plug p⟩
  | @tag t x _ i =>
    refine ⟨?_,fun _ _ w p => by rw [passApply]; exact i.2 w p⟩
    rcases boxCases t with h|h
    · obtain ⟨b,rfl⟩ := h
      rw [passLam]
      exact i.1
    rw [passOther h]
    exact .tag i.1

theorem Rep.pass (e : Rep t x) : Rep (RangeH.pass t) (RangeH.pass x) :=
  (develops e).1

theorem Rep.passes (e : Rep t x) (n) : Rep (RangeH.passes n t) (RangeH.passes n x) := by
  induction n generalizing t x with
  | zero => exact e
  | succ _ i => exact i e.pass

theorem Rep.sync (e : Rep t x) (h : Rep u y) (s : Sync t u) : Sync x y := by
  obtain ⟨n,k⟩ := s
  exact ⟨n,(e.passes n).reflect (h.passes n) k⟩

theorem Trim.pass (p : Trim t u) : RangeH.pass t = RangeH.pass u := by
  have pair {x y t u : Tm} (f : Tm → Tm → Tm) (p : x = y) (q : t = u) : f x t = f y u := by
    rw [p,q]
  induction p with
  | var => rfl
  | abs _ i => exact congrArg lam i
  | app h _ i j =>
    cases h with
    | var | app => exact pair ap i j
    | abs | drop => exact pair inst (lam.inj i) j
  | drop _ i => exact (passLam _).trans i

theorem Trim.sync (p : Trim t u) : Sync t u := by
  refine ⟨1,?_⟩
  change Twin (RangeH.pass t) (RangeH.pass u)
  rw [p.pass]
  exact .refl _ _

end RangeH.Marks.Wrap
