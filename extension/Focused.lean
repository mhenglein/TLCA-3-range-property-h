import extension.CallDemand

/- Retain the context of a failed comparison. In particular, do
   not descend into a piece which becomes dispensable when put
   back into the surrounding term. -/
namespace RangeH.Marks.Clock
open Tm Frontier

def Focus (c : Aim) (C : Tm → Tm) (x y a b : Tm) : Prop :=
  match c with
  | .equal => H (C x) (C y)
  | .source => Sync (C x) (C y)
  | .target => Sync (C b) (C a)
  | .interval => ∀ t, Approx b t → Approx t a → H (C b) (C t)

namespace Focus
variable {c : Aim} {C : Tm → Tm} {x y z a b u v : Tm} {k : Nat}

theorem whole : Focus c id x y a b ↔ c.agrees x y a b := by cases c <;> rfl

theorem lift (s : Slot C) (l : Approx x y) (r : Approx b a) (p : c.agrees x y a b) :
    Focus c C x y a b := by
  cases c with
  | equal => exact s.eqH p
  | source => exact s.sync l p
  | target => exact s.sync r p
  | interval => exact fun t d e => s.eqH (p t d e)

theorem live (s : Slot C) (i : Red x a) (j : Red y b) (r : Approx b a)
    (h : ¬ Focus c C x y a b) (p : Sync (C z) (C x)) : Sol z := by
  apply Classical.byContradiction
  intro e
  have t := (s.sync (blank z) (show Sync bot z from
    ⟨0,.erase not_sol_bot (fun _ => e)⟩)).trans p
  have m {u} (q : Approx u a) : Sync (C bot) (C u) :=
    demandSlot s (Directed.below ⟨_,_,.refl _,i,q⟩) t
  have n := demandSlot s (Directed.below ⟨_,_,j,i,r⟩) t
  apply h
  cases c with
  | equal => exact (t.symm.trans n).eqH
  | source => exact t.symm.trans n
  | target => exact (m r).symm.trans (m (.refl _ _))
  | interval => exact fun _ _ q => ((m r).symm.trans (m q)).eqH

private theorem one {D : Tm → Tm} (p : Turn x u) (q : Turn y v) (l : Approx x y) (t : Sol x)
    (s : ∀ ⦃x y u v⦄, Paired x y u v → Paired (C x) (D y) (C u) (D v)) :
    Sync (C x) (D y) ↔ Sync (C u) (D v) := by
  induction p generalizing y v C D with
  | beta =>
    cases l with
    | erase w => exact (w t).elim
    | app e d =>
      cases e with
      | erase w => exact (w t.left).elim
      | abs k =>
        cases q with
        | more g => cases g
        | beta => exact (s (.beta (pairRefl k) (pairRefl d))).sync
  | @more f g a _ p _ i j =>
    cases l with
    | erase w => exact (w t).elim
    | @app _ _ _ b e d =>
      obtain ⟨_,k,l,_⟩ := p.matching e t.left
      cases q with
      | beta => cases k
      | more h q =>
        cases k.unique h
        have aux : ∀ ⦃x y u v⦄, Paired x y u v →
            Paired (C (ap x a)) (D (ap y b)) (C (ap u a)) (D (ap v b)) :=
          fun _ _ _ _ z => s (.app z (pairRefl d))
        exact (i (C := fun x => C (ap x a)) (D := fun x => D (ap x b)) h e t.left aux).trans
          (j q (.app l d) (t.fwd p.red.apL) s)


theorem along (s : Slot C) (l : Approx x y) (t : Sol x) (p : Turns k x u) (q : Turns k y v) :
    Sync (C x) (C y) ↔ Sync (C u) (C v) := by
  induction p generalizing y with
  | nil => cases q; rfl
  | next h _ i =>
    cases q with | next d e =>
    obtain ⟨_,f,g,_⟩ := h.matching l t
    cases f.unique d
    exact (one (C := C) (D := C) h d l t (fun _ _ _ _ => pairedSlot s)).trans
      (i g (t.fwd h.red) e)

theorem undo {n : Nat} {f g : Tm} (s : Slot C) (l : Approx x y) (t : Sol x)
    (p : Turns k x u) (q : Turns k y v) (r : Approx b a) (w : Sol b)
    (i : Turns n a f) (j : Turns n b g) (h : Focus c C u v f g) : Focus c C x y a b := by
  cases c with
  | equal => exact (s.eqH p.red.eqH).trans (H.trans h (s.eqH q.red.eqH).symm)
  | source => exact (along s l t p q).mpr h
  | target => exact (along s r w j i).mpr h
  | interval =>
    intro z e d
    obtain ⟨_,m,u,v⟩ := Turns.between w j i e d
    exact (s.eqH j.red.eqH).trans ((h _ u v).trans (s.eqH m.red.eqH).symm)

theorem abs (t : Sol (lam b)) (h : Focus c (fun z => C (lam z)) x y a b) :
    Focus c C (lam x) (lam y) (lam a) (lam b) := by
  cases c with
  | equal | source | target => exact h
  | interval =>
    intro z e d
    cases e with
    | erase w => exact (w t).elim
    | abs k =>
      cases d with
      | erase w => exact (w ((Shape.abs k).sol t)).elim
      | abs d => exact h _ k d

theorem app {x' y' a' b' : Tm} (t : Sol (ap b b'))
    (i : Red x a) (j : Red y b) (i' : Red x' a')
    (r : Approx b a) (r' : Approx b' a')
    (p : ∀ u, Below u x' → Focus c (fun z => C (ap z u)) x y a b)
    (q : ∀ u, Below u x → Focus c (fun z => C (ap u z)) x' y' a' b') :
    Focus c C (ap x x') (ap y y') (ap a a') (ap b b') := by
  have byx := Directed.below ⟨_,_,j,i,r⟩
  have refl : Below x' x' := .eq (.refl _)
  have ub := Directed.below ⟨_,_,.refl _,i',r'⟩
  cases c with
  | equal => exact H.trans (p _ refl) (q _ byx)
  | source => exact Sync.trans (p _ refl) (q _ byx)
  | target => exact Sync.trans (p _ ub) (q _ (.eq i.eqH.symm))
  | interval =>
    intro z e d
    cases e with
    | erase w => exact (w t).elim
    | app l k =>
      cases d with
      | erase w => exact (w ((Shape.app l k).sol t)).elim
      | app m n => exact (p _ ub _ l m).trans (q _ (Directed.below ⟨_,_,.refl _,i,m⟩) _ k n)

end Focus

end RangeH.Marks.Clock
