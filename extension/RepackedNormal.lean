import extension.RepackedRows

/- Each call exposes a pair. Selecting its first field discards the
   recursive tail, so every call reaches the same normal form. -/
namespace RangeH.Marks.Clock.RepackedRows
open Tm Frontier Guard

def nf := lam (ap (ap (v 0) ident) (lam (ap (v 0) ident)))

theorem normal : OneRedex.Normal nf := by
  have h : OneRedex.Normal (ap (v 0) ident) := .app (.var _) (.var _) (.abs (.var _))
  exact .abs (.app (.app (.var _)) h (.abs h))

private theorem firstField (n i) : Red (ap (trail i (call n)) first) ident := by
  have p := Red.beta (ap (ap (v 0) ident) (row n)) first
  have q : Red (ap first ident) (lam ident) := .beta _ _
  exact (trailOpen n i).apL.trans (p.trans (q.apL.trans (.beta _ _)))

private theorem exposeBase (x) : Red (ap base x) (lam (ap (v 0) (ap (wk x) first))) :=
  .beta _ _

theorem entryRed (n i) : Red (entry n i) (lam (ap (v 0) ident)) := by
  have p := exposeBase (trail i (call (n+1)))
  rw [show wk (trail i (call (n+1))) = trail i (call (n+1)) from (trailClosed _ _).weak _] at p
  exact ((iterRed (n-i)).apL.trans p).trans (firstField _ _).apR.lam

theorem normalizes (n) : Red (call n) nf :=
  (opens n).red.trans (entryRed n 0).apR.lam

theorem noTie (n) : ¬ Tied (call n) := by
  rintro ⟨_,l,r,e⟩
  exact e (oneClassOfNormal (normalizes n) normal _ l r)

theorem notId (n) : ¬ H (iter n) ident := by
  intro h
  obtain ⟨_,l,q⟩ := splitLam (identityIff.mp ((iterRed n).eqH.symm.trans h))
  cases l
  obtain ⟨_,e,_⟩ := splitLam q
  cases e

private theorem inspectFirst (n x) : Red (ap (ap (iter n) x) ident) (ap x first) := by
  have p := Red.beta (ap (v 0) (ap (wk x) first)) ident
  change Red _ (ap ident (ap (inst (wk x) ident) first)) at p
  rw [inst_wk] at p
  exact ((iterRed n).apL.trans (exposeBase x)).apL.trans (p.trans (.beta _ _))

theorem required (n i) : Required (entry n i) := by
  refine ⟨_,_,rfl,notId _,?_⟩
  intro p
  have h := (inspectFirst (n-i) bot).eqH.symm.trans ((H.app p.eqH (.refl ident)).trans
    (inspectFirst (n-i) (trail i (call (n+1)))).eqH)
  have q := h.trans (firstField _ _).eqH
  exact not_sol_bot (q.symm.sol (.under (.var _ _))).left

end RangeH.Marks.Clock.RepackedRows
