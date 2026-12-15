import extension.TwoEventBody
import extension.FixedInputs

/- A transposed body W(u,v) = u (v (F v)). The argument comparison
   itself detects the fixed-input test. One particular middle suffices. -/
namespace RangeH.Marks.Clock.TwoEvent.Switch
open Tm Frontier FixedOperator

def top (t : Tm) := lam (ap (v 0) t)

def A (f : Tm) := lam (ap D (lam (ap (v 1) (ap (v 0) (ap f (v 0))))))
def B (f : Tm) := lam (ap ident (ap (v 0) (ap f (v 0))))

variable {f x y l r : Tm}

private theorem bound (h : Closed f) (n) : Bdd n f := by
  simpa using h.mapRen (r := id) (m := n) (by intro _ i; omega)

theorem event (c : Closed f) : Turns 2 (ap D (A f)) (ap D (B f)) := by
  have e := Turn.beta (ap D (lam (ap (v 1) (ap (v 0) (ap f (v 0)))))) ident
  change Turn _ (ap D (B (sub (up (push ident v)) f))) at e
  rw [c.fixed] at e
  exact .next (.beta _ _) (.next e (.nil _))

theorem first (c : Closed f) : Red (A f) (top (ap f ident)) := by
  have e := Red.beta (ap (v 1) (ap (v 0) (ap f (v 0)))) ident
  change Red _ (ap (v 0) (ap ident (ap (sub (push ident v) f) ident))) at e
  rw [c.fixed] at e
  exact ((Red.beta (ap (v 0) ident) _).trans
    (e.trans (Red.beta (v 0) (ap f ident)).apR)).lam

theorem second (f) : Red (B f) (top (ap f (v 0))) :=
  (Red.beta (v 0) _).lam

theorem read (t) : Red (ap D (top t)) (inst t ident) :=
  (Red.beta (ap (v 0) ident) _).trans
    ((Red.beta (ap (v 0) t) ident).trans (.beta _ _))

theorem start (c : Closed f) : Red (ap D (A f)) (ap f ident) := by
  have e := (first c).apR.trans (read _)
  change Red _ (ap (sub (push ident v) f) ident) at e
  rwa [c.fixed] at e

private theorem reflect (h : Below (top x) (top y)) : Below x y := by
  obtain ⟨_,_,p,q,e⟩ := (bodyBelow h).directed
  obtain ⟨_,_,rfl,i,j⟩ := splitNeutral (.var _) p
  obtain ⟨_,_,rfl,_,v⟩ := splitNeutral (.var _) q
  cases Rule.variableFixed i
  cases e with
  | erase d => exact (d (.app (.var _ _))).elim
  | app _ t => exact Directed.below ⟨_,_,j,v,t⟩

theorem openLower (c : Closed f) :
    Below (ap f ident) (ap f (v 0)) ↔ Below (ap f ident) (ap f bot) := by
  constructor
  · intro h
    obtain ⟨_,_,p,q,e⟩ := h.directed
    have m := e.mapSub (s := push bot v) (r := push bot v) (fun _ => .refl _ _)
    have a := q.mapSub (s := push bot v) (r := push bot v) (fun _ => .refl _)
    rw [sub,c.fixed] at a
    rw [Closed.fixed (p.bdd (show Closed (ap f ident) from ⟨c,ci⟩))] at m
    exact Directed.below ⟨_,_,p,a,m⟩
  exact fun h => h.trans (.app (.refl _) (.least _))

theorem comparison (c : Closed f) :
    Below (A f) (B f) ↔ Below (ap f ident) (ap f bot) := by
  rw [Below.congr (first c).eqH (second f).eqH,← openLower c]
  exact ⟨reflect,fun h => .abs (.app (.refl _) h)⟩

/-- Any directed certificate for the open comparison gives an
    intermediate obtained by erasing u in the upper reduct. -/
theorem realise (c : Closed f) (s : Sol (ap f ident)) (p : Red (ap f ident) l)
    (q : Red (ap f (v 0)) r) (h : Approx l r) :
    let z := top (inst r bot)
    Closed (A f) ∧ Closed (B f) ∧ Closed z ∧
    Sol (ap D (A f)) ∧ Sol (ap D (B f)) ∧ Sol (ap D z) ∧
    Turns 2 (ap D (A f)) (ap D (B f)) ∧
    Red (A f) (top l) ∧ Red (B f) (top r) ∧ Approx (top l) z ∧ Approx z (top r) ∧
    (H (ap D (A f)) (ap D z) ↔ H (ap f ident) (ap f bot)) := by
  have cl : Closed l := p.bdd ⟨c,ci⟩
  have step : Red (ap f bot) (inst r bot) := by
    have v := q.mapSub (s := push bot v) (r := push bot v) (fun _ => .refl _)
    rw [sub,c.fixed] at v
    exact v
  have cr : Closed (inst r bot) := step.bdd ⟨c,co⟩
  have left : Approx l (inst r bot) := by
    have t := h.mapSub (s := push bot v) (r := push bot v) (fun _ => .refl _ _)
    rw [cl.fixed] at t
    exact t
  have right : Approx (inst r bot) r := by
    have b : Bdd 1 r := q.bdd ⟨bound c _,Nat.zero_lt_succ _⟩
    have t := (Shape.refl false r).mapSub (s := push bot v) (r := push (v 0) v)
      (by intro i; cases i with
          | zero => exact blank _
          | succ i => exact .var _)
    rw [b.fix (s := push (v 0) v) (by intro i k; cases i <;> first | rfl | omega)] at t
    exact t
  have u := start c
  have v := event c
  have w : Red (ap D (top (inst r bot))) (inst r bot) := by
    have e := read (inst r bot)
    unfold inst at e
    rw [cr.fixed] at e
    exact e
  exact ⟨by simp [Closed,A,D,ident,Bdd,bound c],by simp [Closed,B,ident,Bdd,bound c],
    ⟨Nat.zero_lt_succ _,bound cr _⟩,s.back u,(s.back u).fwd v.red,((left.sol (s.fwd p)).back w),v,
    (first c).trans p.apR.lam,(second f).trans q.apR.lam,
    .abs (.app (.var _) left),.abs (.app (.var _) right),
    ⟨fun h => u.eqH.symm.trans (h.trans (w.eqH.trans step.eqH.symm)),
      fun h => u.eqH.trans (h.trans (step.eqH.trans w.eqH.symm))⟩⟩

/-- It suffices to test this family with its designated middle.
    The closedness and solvability obligations are included above. -/
theorem criterion : AntisymmetricH ↔
    ∀ f l r, Closed f → Sol (ap f ident) → Red (ap f ident) l →
      Red (ap f (v 0)) r → Approx l r →
      H (ap D (A f)) (ap D (top (inst r bot))) := by
  constructor
  · intro e f l r c s p q h
    obtain ⟨ca,cb,cz,sa,sb,sz,g,a,b,j,k,_⟩ := realise c s p q h
    exact (FixedOperator.criterion true).mp e _ _ _ _ _ ca cb cz sa sb sz g a b j k
  intro e
  apply reverseCriterion.mpr
  intro f c h
  by_cases s : Sol (ap f ident)
  · obtain ⟨l,r,p,q,i⟩ := ((openLower c).mpr h).directed
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,w⟩ := realise c s p q i
    exact w.mp (e f l r c s p q i)
  exact .uns s (fun d => s (belowSol (.app (.refl _) (.least _)) d))

end RangeH.Marks.Clock.TwoEvent.Switch
