import extension.ForwardTransfer

/- Forwarding need not identify the two operators. The returned
   operator stores a second occurrence of the fresh variable. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard Code

namespace Shared
def useTwice := lam (ap (lam (box (ap (v 1) bot) (v 0))) (v 0))
def afterI := lam (box (ap ident bot) (v 0))
def first := lam (box (ap (v 0) bot) (v 0))
def second := lam (box bot (v 0))
def discard := lam ident

theorem step : Turn (ap useTwice ident) (ap afterI ident) := .beta _ _

theorem passesOn : Forwards 1 (ap useTwice ident) :=
  ⟨_,_,lam (box (ap (v 1) bot) (v 0)),rfl,.next (.beta _ _) (.nil _)⟩

theorem firstRed : Red useTwice first :=
  (Red.beta (box (ap (v 1) bot) (v 0)) (v 0)).lam

theorem secondRed : Red afterI second :=
  (((Red.beta (v 0) bot).apR).apL).lam.lam

theorem lower : Below afterI useTwice := by
  refine (Below.eq secondRed.eqH).trans (Below.trans ?_ (.eq firstRed.eqH.symm))
  exact .abs (.abs (.app (.app (.refl _) (.least _)) (.refl _)))

theorem strict : ¬ Below useTwice afterI := by
  intro p
  have e : Below first second :=
    (Below.eq firstRed.eqH.symm).trans (p.trans (.eq secondRed.eqH))
  have l : Red (ap (ap first discard) (pick false)) ident :=
    (Red.beta (box (ap (v 0) bot) (v 0)) discard).apL.trans
      ((projL (ap discard bot) discard).trans (.beta _ _))
  have r : Red (ap (ap second discard) (pick false)) bot :=
    (Red.beta (box bot (v 0)) discard).apL.trans (projL bot discard)
  have t : Below ident bot := (Below.eq l.eqH.symm).trans
    (((e.app (.refl _)).app (.refl _)).trans (.eq r.eqH))
  obtain ⟨_,_,i,j,k⟩ := t.directed
  exact not_sol_bot ((k.sol (sol_ident.fwd i)).back j)

private theorem needs {f : Tm} (x y : Tm) (p : Red (ap f ident) (box x ident))
    (q : Red (ap f bot) (box y bot)) : Required (ap f ident) := by
  refine ⟨_,_,rfl,?_,?_⟩
  · intro e
    have s := q.eqH.symm.trans ((e.app (.refl bot)).trans (Red.beta (v 0) bot).eqH)
    exact not_sol_bot (s.sol (boxSol ..))
  intro e
  have s := (projR x ident).eqH.symm.trans (H.trans
    ((p.eqH.symm.trans (e.eqH.symm.trans q.eqH)).app (.refl (pick true))) (projR y bot).eqH)
  exact not_sol_bot (s.sol sol_ident)

theorem required : Required (ap useTwice ident) ∧ Required (ap afterI ident) := by
  refine ⟨needs (ap ident bot) (ap bot bot) ?_ ?_,needs (ap ident bot) (ap ident bot)
    (.beta _ _) (.beta _ _)⟩
  · exact firstRed.apL.trans (.beta _ _)
  exact firstRed.apL.trans (.beta _ _)

end Shared

end RangeH.Marks.Clock
