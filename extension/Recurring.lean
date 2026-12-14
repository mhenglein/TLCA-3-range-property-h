import extension.Captured

/- Two different single contractions, each incurring unbounded loss.
   They still give a proper structural pair agreeing after one pass. -/
namespace RangeH.Marks.Clock
namespace Recurring
open Tm Frontier

def shell (m t) := ap (lam (wk t)) m
def guard (x) := lam (ap (v 0) (ap delta (wk x)))
def seed := lam (shell bot (shell ident (guard (v 0))))
def short (m) := lam (shell m (guard (v 0)))
def source := ap delta seed
def lower := ap delta (short bot)
def upper := ap delta (short ident)

def outer : Contraction :=
  ⟨.right delta (.abs .hole),wk (shell ident (guard (v 0))),bot⟩
def inner : Contraction :=
  ⟨.right delta (.abs (.left (.abs .hole) bot)),wk (guard (v 1)),ident⟩

theorem closed : Closed source := by
  simp [Closed,source,seed,delta,shell,guard,ident,bot,wk,ren,inc,Bdd]

theorem selected :
    Serial source [outer] upper ∧ Serial source [inner] lower ∧ outer.ctx ≠ inner.ctx :=
  ⟨.cons outer (.nil _),.cons inner (.nil _),by intro e; cases e⟩

def next (a) := lam (ap (v 0) a)

theorem runs :
    Complete 4 source (next source) ∧
    Complete 3 lower (next lower) ∧ Complete 3 upper (next upper) := by
  refine ⟨⟨.next (.beta _ _) (.next (.beta _ _) (.next (.beta _ _)
    (.next (.beta _ _) (.nil _)))),?_⟩,
    ⟨.next (.beta _ _) (.next (.beta _ _) (.next (.beta _ _) (.nil _))),?_⟩,
    ⟨.next (.beta _ _) (.next (.beta _ _) (.next (.beta _ _) (.nil _))),?_⟩⟩
  all_goals intro _ h; cases h

private theorem nextSol (x) : Sol (next x) := .under (.app (.var _ _))

theorem lowerSol : Sol lower := (nextSol _).back runs.2.1.1.red

theorem comparison : Approx lower upper :=
  .app (.refl _ _) (.abs (.app (.refl _ _) (.erase not_sol_bot (by simp))))

theorem afterOne : pass lower = pass upper := rfl

theorem distinct : ¬ Twin lower upper := by
  have s : Sol (shell bot (guard (v 0))) := (nextSol _).back (Red.beta _ _)
  intro h
  cases h with
  | erase e => exact e lowerSol
  | app _ d =>
    cases d with
    | erase e => exact e (.under s)
    | abs d =>
      cases d with
      | erase e => exact e s
      | app _ a => exact not_sol_bot ((Twin.flip a).sol sol_ident)

private theorem done (x) : Complete 0 (ap (v 0) x) (ap (v 0) x) := by
  refine ⟨.nil _,?_⟩
  intro _ h
  cases h with | more p => cases p

private theorem loss {t} (h : Complete 3 t (next t)) (n) : Loss source t n := by
  have s := (nextSol _).back runs.1.1.red
  induction n with
  | zero => exact .stop _ _
  | succ n i =>
    exact .run s runs.1 h (.under (nextSol _) (.right (.app (.var _ _)) (done _) (done _) i))

theorem both (n) : Loss source lower n ∧ Loss source upper n :=
  ⟨loss runs.2.1 n,loss runs.2.2 n⟩

theorem persistent : Persistent inner ∧ Persistent outer := by
  constructor
  · apply persistentOfUnlimited
    rintro ⟨n,h⟩
    exact Nat.not_succ_le_self n (h.2 _ (both (n+1)).1)
  apply persistentOfUnlimited
  rintro ⟨n,h⟩
  exact Nat.not_succ_le_self n (h.2 _ (both (n+1)).2)

end Recurring

end RangeH.Marks.Clock
