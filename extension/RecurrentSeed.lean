import extension.RepackedRows

namespace RangeH.Marks.Clock.RepackedRows
open Tm Frontier OneRedex

def emitter := lam (lam (lam (ap (ap (v 0) (ap (ap (v 2) (v 2)) (v 1)))
  (ap (ap (v 1) (v 1)) base))))
def stream := ap (ap emitter emitter) seed

theorem streamClosed : Closed stream := by
  have h : Closed emitter := by simp [Closed,Bdd,emitter,base,first]
  exact ⟨⟨h,h⟩,seedClosed⟩

private def freshCall := ap (ap (v 1) (v 1)) base
private def waiting := lam (Guard.raw (ap (ap emitter emitter) (v 1)) freshCall)

private theorem freshNormal : Normal freshCall :=
  .app (.app (.var _)) (.app (.var _) (.var _) (.var _))
    (.abs (.abs (.app (.var _) (.var _) (.app (.var _) (.var _) (.abs (.abs (.var _)))))))

private theorem emitterNormal : Normal emitter :=
  .abs (.abs (.abs (.app (.app (.var _))
    (.app (.var _) (.var _) (.app (.app (.var _))
      (.app (.var _) (.var _) (.var _)) (.var _))) freshNormal)))

private theorem seedNormal : Normal seed :=
  .abs (.abs (.abs (.app (.app (.var _)) (.app (.var _) (.var _) (.abs (.var _)))
    (.app (.var _) (.var _) (.app (.app (.var _)) (.app (.var _) (.var _) (.var _))
      (.abs (.app (.var _) (.var _) (.abs (.app (.var _) (.var _) (.var _))))))))))

private theorem unchanged {x y} (h : Normal x) (r : Red x y) : x = y := by
  induction r with
  | refl => rfl
  | step p _ ih => cases NormalTest.fixed h p; exact ih h

private theorem headCases {f} (r : Red (ap emitter emitter) f) :
    f = ap emitter emitter ∨ Red waiting f := by
  rcases Guard.splitApp r with ⟨_,_,rfl,p,q⟩|⟨_,p,q⟩
  · cases unchanged emitterNormal p
    cases unchanged emitterNormal q
    exact .inl rfl
  cases unchanged emitterNormal p
  exact .inr q

/- Before consuming the seed the right child is still a normal
   open term. After consumption the left child is another reduct
   of the stream, even if the right child has been normalized. -/
theorem streamCases {u} (r : Red stream u) :
    (∃ t, Turn u (Guard.raw t (call 0))) ∨
    ∃ t z, u = Guard.raw t z ∧ Red stream t ∧ Red (call 0) z := by
  rcases Guard.splitApp r with ⟨_,_,rfl,p,q⟩|⟨_,p,q⟩
  · cases unchanged seedNormal q
    left
    rcases headCases p with rfl|h
    · have step : Turn (ap emitter emitter) waiting := .beta _ _
      exact ⟨stream,.more step (.beta _ _)⟩
    obtain ⟨_,rfl,d⟩ := Guard.splitLam h
    obtain ⟨a,_,rfl,_,b⟩ := Guard.rawInv d
    cases unchanged freshNormal b
    exact ⟨sub (up (push seed v)) a,.beta _ _⟩
  rcases headCases p with e|h
  · cases e
  exact .inr (Guard.rawInv (a := stream) (b := call 0) ((Guard.contract (x := seed) h).trans q))

theorem regenerate {u} (r : Red stream u) : Inside u (call 0) := by
  have aux {t} (n) (b : Guard.depth t < n) (p : Red stream t) (e : Inside u t) :
      Inside u (call 0) := by
    induction n generalizing t with
    | zero => omega
    | succ n ih =>
      rcases streamCases p with ⟨_,h⟩|⟨_,_,rfl,k,_⟩
      · exact (e.next h).under.right
      simp only [Guard.raw,Guard.depth] at b
      exact ih (by omega) k e.under.left.right
  exact aux _ (Nat.lt_succ_self _) r (.refl _)

end RangeH.Marks.Clock.RepackedRows
