import extension.ReturnHole

/- The masked test returns the free variable even in a live
   pruning. Supplying the original argument therefore gives
   a positive prefix. Its endpoint has a common pruning with a
   renamed, raised descendant of the auxiliary term. -/
namespace RangeH.Marks.Clock
open L Events Frontier

namespace Hole
variable {z t : L} {a x y : Tm} {rs : List Rank} {m : Nat}

private theorem variableRun (e : Approx z.raw y) (s : Sol z.raw) (k : y ≠ .v 0)
    (h : Red y (.v 0)) :
    ∃ rs p, Run z rs ∧ 0 < rs.length ∧ state z rs.length = v p 0 := by
  obtain ⟨_,r,l⟩ := followRight e h
  have a := s.fwd r
  cases l with
  | erase i => exact (i a).elim
  | var =>
    obtain ⟨rs,j⟩ := runExists s
    obtain ⟨p,d⟩ := endsAtVariable j r
    refine ⟨_,_,j,?_,d⟩
    cases rs with
    | cons => exact Nat.zero_lt_succ _
    | nil =>
      change z = _ at d
      subst z
      cases e with
      | erase w => exact (w s).elim
      | var => exact (k rfl).elim

theorem Test.jump (h : Test m 0 y z t) (s : Sol z.raw) (k : y ≠ .v 0)
    (e : Red y (.v 0)) (r : Run z rs) :
    ∃ i u, 0 < i ∧ i ≤ rs.length ∧ Relation.TransGen (Skip m) u t ∧ Shadow id (state z i) u := by
  obtain ⟨d,u,v,a,l,pos,b⟩ := h
  let f := consL u fresh
  obtain ⟨j,w⟩ := b f ⟨fun _ => rfl,by rw [liftBy,liftId]; rfl⟩
  have sf := w.flip.sol s
  have sd : Sol d.raw := by
    rw [rawFill] at sf
    exact Sol.pull sf
  obtain ⟨ps,p,g,lt,eq⟩ := variableRun a sd k e
  obtain ⟨_,r'⟩ := runExists sf
  cases (j.equalRun sf r').unique r
  obtain ⟨le,i⟩ := substitute g f r'
  have term := sf.fwd (located r' le)
  have q := (compare stableEq j sf r' le).1
  have c := (Focus.along .hole j.raw sf (reached r' le) (reached r le)).mp ⟨0,w⟩
  rw [eq] at i
  rw [i] at term q c
  change Sol (rise p u).raw at term
  rw [rawRise] at term
  have descent := (pos term).resolve_left (fun b => k b.1)
  exact ⟨_,_,lt,le,descent p,_,q,Link.raise stableEq l rfl,c⟩

theorem Returns.bypass (h : Returns y) (p : Approx x y) : Bypass x := by
  rintro m a z t rs rfl l k s r _
  obtain ⟨_,_,e,g,b⟩ := h
  exact (e.test (approxTrans l.raw p) k).jump s g b r

def NoReturn (x : Tm) := ∀ y, Approx x y → ¬ Returns y

end Hole

end RangeH.Marks.Clock
