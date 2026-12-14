import extension.HeadChain

/- Exchanging two applications whose head is a lambda does not
   change any of the tests on surrounding redexes. -/
namespace RangeH.Marks.Clock
open Tm

namespace HeadChain

inductive Block : Tm → Prop where
  | lam (b) : Block (.lam b)
  | more {f a} : Block f → Block (.ap f a)

inductive Like : Tm → Tm → Prop where
  | var (i) : Like (v i) (v i)
  | app {f g a b} : Like f g → Like a b → Like (ap f a) (ap g b)
  | abs {b d} : Like b d → Like (lam b) (lam d)
  | hide {f g a b} : Block f → Block g → Like (ap f a) (ap g b)

variable {a b d e f g t u : Tm} {n m : Nat}

theorem Block.ren (h : Block t) (r) : Block (RangeH.ren r t) := by
  induction h with
  | lam => exact .lam _
  | more _ i => exact .more i

theorem Block.sub (h : Block t) (s) : Block (RangeH.sub s t) := by
  induction h with
  | lam => exact .lam _
  | more _ i => exact .more i

theorem First.free (h : First t d) (l : Block t) : False := by
  induction h with
  | here => cases l with | more l => cases l
  | more _ i => cases l with | more l => exact i l

theorem Like.refl (t) : Like t t := by
  induction t with
  | v => exact .var _
  | lam _ i => exact .abs i
  | ap _ _ i j => exact .app i j

theorem Like.flip (h : Like t u) : Like u t := by
  induction h with
  | var => exact .var _
  | abs _ i => exact .abs i
  | app _ _ i j => exact .app i j
  | hide i j => exact .hide j i

theorem Like.ren (h : Like t u) (r) : Like (RangeH.ren r t) (RangeH.ren r u) := by
  induction h generalizing r with
  | var => exact .var _
  | abs _ i => exact .abs (i _)
  | app _ _ i j => exact .app (i _) (j _)
  | hide i j => exact .hide (i.ren _) (j.ren _)

theorem Like.fill (h : Like t u) {s r : Env} (l : ∀ i, Like (s i) (r i)) :
    Like (sub s t) (sub r u) := by
  induction h generalizing s r with
  | var => exact l _
  | abs _ i =>
    refine .abs (i ?_)
    intro k
    cases k with
    | zero => exact .var _
    | succ k => exact (l k).ren _
  | app _ _ i j => exact .app (i l) (j l)
  | hide i j => exact .hide (i.sub _) (j.sub _)

theorem Like.plug (h : Like t u) (l : Like a b) : Like (inst t a) (inst u b) := by
  refine h.fill ?_
  intro i
  cases i with
  | zero => exact l
  | succ => exact .var _

theorem First.match (h : First t d) (l : Like t u) : ∃ e, First u e ∧ Like d e := by
  induction h generalizing u with
  | here =>
    cases l with
    | app h g => cases h; exact ⟨_,.here _,g⟩
    | hide h => cases h
  | more h i =>
    cases l with
    | app l _ =>
      obtain ⟨_,k,w⟩ := i l
      exact ⟨_,.more k,w⟩
    | hide g => exact (h.free g).elim

theorem Runs.match (h : Runs n f a) (l : Like f g) (r : Like a b) : Runs n g b := by
  induction h generalizing g b with
  | nil => exact .nil _ _
  | next h _ i =>
    cases l with | abs l =>
    obtain ⟨_,k,w⟩ := h.match l
    exact .next k (i r (w.plug r))

theorem selected (l : Like f g) (r : Like a b) (n) :
    (test n).selects f a = (test n).selects g b := by
  cases l with
  | var | app | hide => rfl
  | abs l =>
    apply Bool.eq_iff_iff.mpr
    constructor
    · exact fun h => checkSpec.mpr ((checkSpec.mp h).match (.abs l) r)
    exact fun h => checkSpec.mpr ((checkSpec.mp h).match (.abs l.flip) r.flip)

theorem Like.ctx (h : Like t u) (C : Context) : Like (C.atTerm t) (C.atTerm u) := by
  induction C with
  | hole => exact h
  | abs _ i => exact .abs i
  | left _ _ i => exact .app i (.refl _)
  | right _ _ i => exact .app (.refl _) i

theorem likeExact (h : Like t u) (C : Context) (k : ∀ w, (test n).Exact w t u) (w) :
    (test n).Exact w (C.atTerm t) (C.atTerm u) := by
  induction C generalizing w with
  | hole => exact k _
  | abs _ i => exact (i _).abs
  | left c _ i => exact (i _).app (.refl _ _ _) (selected (h.ctx c) (.refl _) _)
  | right _ c i => exact RedexTest.Exact.app (.refl _ _ _) (i _) (selected (.refl _) (h.ctx c) _)

end HeadChain

end RangeH.Marks.Clock
