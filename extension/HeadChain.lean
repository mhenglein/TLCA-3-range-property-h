import extension.HeadTest

/- Follow a succession of actual head contractions. The head must be
   the first bound variable and have at least one argument. Nothing
   is reduced inside these arguments to pass the test. -/
namespace RangeH.Marks.Clock
open Tm

namespace HeadChain

inductive First : Tm → Tm → Prop where
  | here (d) : First (ap (v 0) d) d
  | more {f a d} : First f d → First (ap f a) d

inductive Runs : Nat → Tm → Tm → Prop where
  | nil (f a) : Runs 0 f a
  | next {n b a d} : First b d → Runs n a (inst d a) → Runs (n+1) (lam b) a

variable {a b d e f g t u : Tm} {n m : Nat} {xs : List Tm}

theorem First.unique (h : First t d) (l : First t e) : d = e := by
  induction h with
  | here => cases l with
    | here => rfl
    | more l => cases l
  | more h i =>
    cases l with
    | here => cases h
    | more l => exact i l

theorem First.step (h : First t d) (l : Par t u) : ∃ e, First u e ∧ Par d e := by
  induction h generalizing u with
  | here =>
    cases l with | ap l r =>
    cases l
    exact ⟨_,.here _,r⟩
  | more h i =>
    cases l with
    | ap l _ =>
      obtain ⟨_,k,w⟩ := i l
      exact ⟨_,.more k,w⟩
    | beta => cases h

theorem First.subst (h : First t d) (s) : First (sub (up s) t) (sub (up s) d) := by
  induction h with
  | here => exact .here _
  | more _ i => exact .more i

theorem First.left (h : First t d) (l : Approx t u) (s : Sol t) :
    ∃ e, First u e ∧ Approx d e := by
  induction h generalizing u with
  | here =>
    cases l with
    | erase h => exact (h s).elim
    | app l r =>
      cases l with
      | erase h => exact (h s.left).elim
      | var => exact ⟨_,.here _,r⟩
  | more _ i =>
    cases l with
    | erase h => exact (h s).elim
    | app l _ =>
      obtain ⟨_,k,w⟩ := i l s.left
      exact ⟨_,.more k,w⟩

theorem First.right (h : First u e) (l : Approx t u) (s : Sol t) :
    ∃ d, First t d ∧ Approx d e := by
  induction h generalizing t with
  | here =>
    cases l with
    | erase h => exact (h s).elim
    | app l r =>
      cases l with
      | erase h => exact (h s.left).elim
      | var => exact ⟨_,.here _,r⟩
  | more _ i =>
    cases l with
    | erase h => exact (h s).elim
    | app l _ =>
      obtain ⟨_,k,w⟩ := i l s.left
      exact ⟨_,.more k,w⟩

theorem First.live (h : First b d) (s : Sol (ap (lam b) a)) :
    Sol (ap a (inst d a)) := by
  have w := s.fwd (Red.beta _ _)
  clear s
  induction h with
  | here => exact w
  | more _ i => exact i w.left

theorem First.peel (h : First b d) (w : EvalN (inst b a) xs m) :
    ∃ ys k, EvalN (ap a (inst d a)) ys k ∧ k ≤ m := by
  induction h generalizing xs m with
  | here => exact ⟨_,_,w,Nat.le_refl _⟩
  | more _ i =>
    cases w with | app w =>
    obtain ⟨_,_,q,l⟩ := i w
    exact ⟨_,_,q, by omega⟩

theorem Runs.bound (h : Runs n f a) (w : EvalN (ap f a) xs m) : 2*n ≤ m := by
  induction h generalizing xs m with
  | nil => omega
  | next l _ i =>
    cases w with | app w =>
    cases w with | pop w =>
    obtain ⟨_,_,g,e⟩ := l.peel w
    have := i g
    omega

theorem Runs.step (h : Runs n f a) (p : Par f g) (q : Par a b) : Runs n g b := by
  induction h generalizing g b with
  | nil => exact .nil _ _
  | next l _ i =>
    cases p with | lam p =>
    obtain ⟨_,j,k⟩ := l.step p
    refine .next j (i q (k.mapSub ?_))
    intro j
    cases j with
    | zero => exact q
    | succ => exact .var _

theorem Runs.subst (h : Runs n f a) (s) : Runs n (sub s f) (sub s a) := by
  induction h with
  | nil => exact .nil _ _
  | next l _ i =>
    rw [sub_inst] at i
    exact .next (l.subst s) i

theorem Runs.live (l : Approx f g) (r : Approx a b) (s : Sol (ap f a)) :
    Runs n f a ↔ Runs n g b := by
  induction n generalizing f g a b with
  | zero => exact ⟨fun _ => .nil _ _,fun _ => .nil _ _⟩
  | succ n i =>
    cases l with
    | erase h => exact (h s.left).elim
    | var | app => constructor <;> intro p <;> cases p
    | abs l =>
      have c := s.left
      cases c with | under c =>
      constructor
      · intro p
        cases p with | next h g =>
        obtain ⟨_,e,f⟩ := h.left l c
        exact .next e ((i r (f.plug r) (h.live s)).mp g)
      intro p
      cases p with | next h g =>
      obtain ⟨_,e,f⟩ := h.right l c
      exact .next e ((i r (f.plug r) (e.live s)).mpr g)

/-- A cutoff is available for any solvable application. -/
theorem last (s : Sol (ap f a)) : ∃ n, Runs n f a ∧ ¬ Runs (n+1) f a := by
  apply Classical.byContradiction
  intro h
  have all (n) : Runs n f a := by
    induction n with
    | zero => exact .nil _ _
    | succ _ i => exact Classical.byContradiction (fun d => h ⟨_,i,d⟩)
  obtain ⟨n,w⟩ := s.toN
  have := (all (n+1)).bound w
  omega

def first : Tm → Option Tm
  | ap (v 0) d => some d
  | ap f _ => first f
  | _ => none

theorem firstSpec : first t = some d ↔ First t d := by
  constructor
  · induction t with
    | v | lam => intro h; cases h
    | ap f a i _ =>
      by_cases e : f = v 0
      · subst f
        intro h
        cases h
        exact .here _
      have k : first (ap f a) = first f := by
        cases f with
        | v j => cases j with
          | zero => exact (e rfl).elim
          | succ => rfl
        | ap | lam => rfl
      rw [k]
      exact fun p => .more (i p)
  intro h
  induction h with
  | here => rfl
  | more h i => cases h <;> exact i

def check : Nat → Tm → Tm → Bool
  | 0, _, _ => true
  | n+1, lam b, a =>
    match first b with
    | some d => check n a (inst d a)
    | none => false
  | _+1, _, _ => false

theorem checkSpec : check n f a = true ↔ Runs n f a := by
  induction n generalizing f a with
  | zero => exact ⟨fun _ => .nil _ _,fun _ => rfl⟩
  | succ n i =>
    cases f with
    | v | ap => constructor <;> intro h <;> cases h
    | lam t =>
      rw [check]
      constructor
      · split
        next h => exact fun e => .next (firstSpec.mp h) (i.mp e)
        next => intro h; cases h
      intro h
      cases h with | next h e =>
      rw [firstSpec.mpr h]
      exact i.mpr e

def test (n : Nat) : RedexTest where
  test b a := check n (lam b) a
  step h l e := checkSpec.mpr ((checkSpec.mp e).step (.lam h) l)
  subst s e := checkSpec.mpr ((checkSpec.mp e).subst s)

theorem testEven (n) : (test n).Even := by
  intro _ _ _ _ h l s
  apply Bool.eq_iff_iff.mpr
  simpa only [test,checkSpec] using (Runs.live (n := n) (.abs h) l s)

end HeadChain

end RangeH.Marks.Clock
