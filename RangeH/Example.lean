import RangeH.Wiring
import RangeH.Statement
namespace RangeH
open Tm Guard Code

/-- One initial challenge suffices to compute the examples. -/
theorem firstFound {e : Listing} (z : e.term 0 = v 0) :
    Found (Config.root.challenge e) 1 := by
  change Found (ap ident (e.term 0)) 1
  rw [z]
  have k : ¬ Hnf (ap ident (v 0)) := by
    intro h
    cases h with
    | neu n => cases n with | app g => cases g
  exact .later k (Found.here (t := v 0) (.neu (.var 0)))

theorem yesTest : H (block 1 (pick false)) ident := by
  have h := chooseL (pad 1) bot
  exact ((h.ap (.refl ident)).eqH).trans (padApp 0 ident)

theorem noTest : H (block 1 (pick true)) bot :=
  ((chooseR (pad 1) bot).ap (.refl ident)).eqH.trans (H.botApp _)

theorem firstPair {e : Listing} (w : Wiring e) (z : e.term 0 = v 0) {x y : Tm}
    (h : H (block 1 x) (block 1 y)) :
    H (ap w.trail.xi x) (ap w.trail.xi y) := by
  have g : Config.root.Live := by intro t m; cases m
  have f := firstFound z
  obtain ⟨_,r,n,_⟩ := f.correct
  have l := w.leftDoomed _ g (n.sol.back r) x y
  have a := w.hitAct _ g.ready 1 f
  have k : H (child (w.node Config.root) x true) (child (w.node Config.root) y true) :=
    treeCongr (.refl _) ((a x).trans (h.trans (a y).symm))
  exact (unfoldTree _ _).eqH.trans ((boxCongr l k).trans (unfoldTree _ _).eqH.symm)

def Worked (f : Tm) :=
  H (ap f (pick false)) (ap f ident) ∧ H (ap f (pick true)) (ap f bot) ∧
  ¬ H (ap f (pick false)) (ap f (pick true))

theorem worked {e : Listing} (w : Wiring e) (z : e.term 0 = v 0) : Worked w.trail.xi := by
  have p := firstPair w z (yesTest.trans (blockI 1).symm)
  have q := firstPair w z (noTest.trans (blockBot 1).symm)
  exact ⟨p,q,fun h => w.trail.distinct (p.symm.trans (h.trans q))⟩

theorem twoFromPrograms (e : Listing) (z : e.term 0 = v 0)
    (h : C num (fun n => tm (e.term n))) : ∃ f, Doubleton f ∧ Worked f := by
  obtain ⟨w⟩ := wire h
  exact ⟨w.trail.xi,w.trail.doubleton w.complete,worked w z⟩

end RangeH
