import extension.ThunkComparison

/- In the image with marker I, a call supplies a delay, never I.
   Marked applications therefore have either a variable operator
   or one ordinary call as operator. Keep this property under
   descent to subterms. -/
namespace RangeH.Marks.Thunk
open Tm Frontier Guard Clock

inductive Plain : Tm → Prop where
  | var (i) : Plain (v i)
  | abs {b} : Plain b → Plain (lam b)
  | call {f a} : Plain f → Plain a → Plain (ap f (delay a))
  | read (i) : Plain (ap (v i) ident)
  | send {f a} : Plain f → Plain a → Plain (ap (ap f (delay a)) ident)

variable {x y t u f a b g z w m : Tm} {n : Nat}

theorem Plain.rename (h : Plain t) (r) : Plain (ren r t) := by
  induction h generalizing r with
  | var => exact .var _
  | abs _ i => exact .abs (i _)
  | call _ _ i j => rw [ren,renDelay]; exact .call (i _) (j _)
  | read => exact .read _
  | send _ _ i j => rw [ren,ren,renDelay]; exact .send (i _) (j _)

theorem Plain.delayTerm (p : Plain t) : Plain (delay t) :=
  .abs (p.rename _)

theorem plain (x) : Plain (encode ident x) := by
  induction x with
  | v => exact .read _
  | lam _ i => exact .abs i.delayTerm
  | ap _ _ i j => exact .send i j

theorem Plain.sides (h : Plain (ap f a)) : Plain f ∧ Plain a := by
  cases h with
  | call p q => exact ⟨p,q.delayTerm⟩
  | read => exact ⟨.var _,.abs (.var _)⟩
  | send p q => exact ⟨.call p q,.abs (.var _)⟩

theorem Plain.body (h : Plain (lam b)) : Plain b := by cases h; assumption

theorem delayNe (x) : delay x ≠ ident := by
  intro e
  have h : wk x = v 0 := lam.inj e
  cases x <;> cases h

theorem Plain.marked (h : Plain (ap f ident)) :
    (∃ i, f = v i) ∨ ∃ g a, f = ap g (delay a) := by
  generalize e : ident = b at h
  cases h with
  | call => exact (delayNe _ e.symm).elim
  | read => exact .inl ⟨_,rfl⟩
  | send => exact .inr ⟨_,_,rfl⟩

theorem Plain.noDelay (h : Plain (ap f ident)) (s) : f ≠ delay s := by
  rcases h.marked with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> intro e <;> cases e

theorem Trim.atVar {i} (p : Trim m t (v i)) : t = v i := by cases p; rfl

theorem Trim.atId (p : Trim m t ident) : t = ident := by
  cases p with | abs p => exact congrArg lam p.atVar

theorem belowId (p : Approx t ident) (s : Sol t) : t = ident := by
  cases p with
  | erase e => exact (e s).elim
  | abs p =>
    cases p with
    | erase e => cases s with | under s => exact (e s).elim
    | var => rfl

def tower (m : Tm) : Nat → Tm → Tm
  | 0, x => x
  | n+1, x => wrap m (tower m n x)

theorem wrapTurn (m x) : Turn (wrap m x) x := by
  have e := Turn.beta (wk x) m
  rw [inst_wk] at e
  exact e

theorem towerRun (m n x) : Turns n (tower m n x) x := by
  induction n with
  | zero => exact .nil _
  | succ _ i => exact .next (wrapTurn _ _) i

theorem Trim.atMarker (p : Trim ident t (ap g ident)) :
    ∃ n f, t = tower ident n (ap f ident) ∧ Trim ident f g := by
  generalize eq : ap g ident = z at p
  induction p generalizing g with
  | var | abs => cases eq
  | app p q =>
    cases eq
    cases q.atId
    exact ⟨0,_,rfl,p⟩
  | drop _ i =>
    obtain ⟨n,f,v,p⟩ := i eq
    exact ⟨n+1,f,congrArg (wrap ident) v,p⟩

end RangeH.Marks.Thunk
