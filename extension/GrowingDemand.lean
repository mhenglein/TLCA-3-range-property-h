import extension.DemandRows

/- Padding creates many nonidentity events. In both examples,
   any such event containing a required call returns a lambda.
   The call may occur at any depth inside the operator. -/
namespace RangeH.Marks.Clock.Iteration
open Tm Frontier Guard RangeH.Marks.Thunk

variable {b : Bool} {x y f a z t : Tm} {m n d : Nat}

private theorem noArgument (h : H f (delay x)) : ¬ Required (ap f a) := by
  rintro ⟨_,_,e,_,k⟩
  cases e
  apply k
  apply demandRight .hole (blank a) (.eq h)
  have r := Paired.beta (pairRefl (.refl _ (wk x))) (pairRefl (blank a))
  rw [inst_wk,inst_wk] at r
  exact r.sync.mpr (.refl _)

private theorem noWrap (p : During d (RangeH.Marks.Thunk.wrap a x) z) : ¬ Required z := by
  cases p with
  | here => exact noArgument (.refl _)
  | inner r e =>
    cases r with
    | nil => cases e
    | next w => cases w

private theorem noPad (p : During d (pad (some b) x) z) : ¬ Required z := by
  cases p with
  | here => exact noArgument (opRed b x).eqH
  | inner r e q =>
    cases b with
    | true =>
      cases r with
      | nil => cases e
      | next w => cases w
    | false =>
      cases r with
      | nil => exact noWrap q
      | next w k =>
        cases (wrapTurn ident (delay x)).unique w
        cases k with
        | nil => cases e
        | next w' => cases w'

inductive Padded (b : Bool) : Tm → Prop where
  | var (i : Nat) : Padded b (v i)
  | abs {x : Tm} : Padded b x → Padded b (lam x)
  | app {f x : Tm} : Neutral f → Padded b f → Padded b x → Padded b (ap f x)
  | drop {a x : Tm} : Padded b a → Padded b x → Padded b (RangeH.Marks.Thunk.wrap a x)
  | extra {x : Tm} : Padded b x → Padded b (pad (some b) x)
  | hold (n : Nat) {x : Tm} : Padded b x → Padded b (ap (iter (some b) n) x)
  | pair (n : Nat) : Padded b (dispatch (some b) (iter (some b) n))
  | run (n : Nat) : Padded b (call (some b) n)

namespace Padded

theorem rename (h : Padded b x) (r) : Padded b (ren r x) := by
  induction h generalizing r with
  | var => exact .var _
  | abs _ i => exact .abs (i _)
  | app e _ _ i j =>
    have p {t} (e : Neutral t) : Neutral (ren r t) := by
      induction e with
      | var => exact .var _
      | app _ i => exact .app i
    exact .app (p e) (i r) (j r)
  | drop _ _ i j =>
    rw [renWrap]
    exact .drop (i r) (j r)
  | @extra x _ i =>
    have e : ren r (pad (some b) x) = pad (some b) (ren r x) := by
      cases b <;> simp only [pad,op,ren,renDelay,ren_wk,Bool.false_eq_true,if_false,if_true] <;> rfl
    rw [e]
    exact .extra (i r)
  | hold _ _ i =>
    rw [ren,(iterClosed ..).weak]
    exact .hold _ (i r)
  | pair n =>
    have e : Closed (dispatch (some b) (iter (some b) n)) :=
      ⟨⟨iterClosed ..,seedClosed _⟩,seedClosed _⟩
    rw [e.weak]
    exact .pair _
  | run => rw [(callClosed ..).weak]; exact .run _

private theorem frameTerm (h : Padded b x) :
    Padded b (lam (lam (ap (v 0) (ap (v 1)
      (ap (ap (ap (v 1) x) x) (incBy (some b) (v 1))))))) :=
  .abs (.abs (.app (.var _) (.var _) (.app (.var _) (.var _)
    (.app (.app (.app (.var _))) (.app (.app (.var _)) (.app (.var _) (.var _) h) h)
      (.abs (.extra (.app (.var _) (.var _) (.var _))))))))

theorem seedTerm : Padded b (seed (some b)) :=
  .abs (frameTerm (.var 2))

theorem iterTerm (n) : Padded b (iter (some b) n) := by
  cases n with
  | zero => exact .abs (.var _)
  | succ n =>
    unfold iter incBy
    rw [show wk (iter (some b) n) = iter (some b) n from (iterClosed ..).weak _]
    exact .abs (.extra (.hold _ (.var _)))

theorem sides (h : Padded b (ap f x)) : Padded b f ∧ Padded b x := by
  cases h with
  | app _ h k => exact ⟨h,k⟩
  | drop a t => exact ⟨.abs (t.rename _),a⟩
  | extra t =>
    cases b with
    | true => exact ⟨.abs (.drop (.var _) (t.rename _)),.abs (.var _)⟩
    | false => exact ⟨.drop (.abs (.var _)) (.abs (t.rename _)),.abs (.var _)⟩
  | hold _ h => exact ⟨iterTerm _,h⟩
  | pair => exact ⟨.hold _ seedTerm,seedTerm⟩
  | run => exact ⟨.pair _,iterTerm _⟩

theorem turn (h : Padded b x) (p : Turn x y) :
    Padded b y ∧ (¬ IdentityCall x → ∀ {d z}, During d x z → Required z → ∃ a, y = lam a) := by
  cases h with
  | var | abs => cases p
  | app e _ _ =>
    have k {x y} (d : Turn x y) (a : Neutral x) : False := by
      induction d with
      | beta => cases a with | app a => cases a
      | more _ _ i => cases a with | app a => exact i a
    exact (k p (.app e)).elim
  | drop _ q =>
    cases (wrapTurn _ _).unique p
    exact ⟨q,fun _ _ _ w r => (noWrap w r).elim⟩
  | @extra x q =>
    refine ⟨?_,fun _ _ _ w r => (noPad w r).elim⟩
    cases b with
    | true =>
      have e := Turn.beta (ap (delay (wk x)) (v 0)) ident
      unfold inst at e
      rw [sub,subDelay,← inst,inst_wk] at e
      cases e.unique p
      exact .drop (.abs (.var _)) q
    | false =>
      cases (Turn.more (wrapTurn ident (delay x)) (wrapTurn ident x)).unique p
      exact q
  | @hold n x q =>
    refine ⟨?_,fun i => (i ⟨_,_,rfl,(iterRed ..).eqH⟩).elim⟩
    cases n with
    | zero => cases (Turn.beta (v 0) x).unique p; exact q
    | succ n => cases (increment _ n x).unique p; exact .extra (.hold _ q)
  | pair =>
    cases (openPair _ _).unique p
    exact ⟨frameTerm seedTerm,fun _ _ _ _ _ => ⟨_,rfl⟩⟩
  | run =>
    cases (opens _ _).unique p
    exact ⟨.abs (.app (.var _) (.var _) (.hold _ (.run _))),fun _ _ _ _ _ => ⟨_,rfl⟩⟩

theorem inside (h : Padded b x) (e : Inside x y) : Padded b y := by
  induction e with
  | refl => exact h
  | left _ i => exact i.sides.1
  | right _ i => exact i.sides.2
  | under _ i => cases i with | abs d => exact d
  | next _ p i => exact (i.turn p).1

theorem last {e : Nat} {w : Tm} (h : Padded b x) (p : Turns m x y)
    (i : ¬ IdentityCall y) (v : During d y z) (k : Required z)
    (r : Turns n x t) (l : m < n) (q : During e t w) : False := by
  induction p generalizing n with
  | nil =>
    cases r with
    | nil => cases l
    | next r a =>
      obtain ⟨_,rfl⟩ := (h.turn r).2 i v k
      cases a with
      | nil => cases q
      | next w => cases w
  | next p _ ih =>
    cases r with
    | nil => cases l
    | next r a =>
      cases p.unique r
      exact ih (h.turn p).1 i v a (Nat.lt_of_succ_lt_succ l)

end Padded

/-- The two positions coincide even if the depths of their required calls differ. -/
theorem sparse (b : Bool) {u s t v w : Tm} {m n d e : Nat}
    (i : Inside (call (some b) 0) u) (a : Turns m u s) (b' : Turns n u t)
    (ms : ¬ IdentityCall s) (nt : ¬ IdentityCall t) (ps : During d s v) (pt : During e t w)
    (sv : Required v) (tw : Required w) : m = n := by
  have h := (Padded.run (b := b) 0).inside i
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun l => h.last b' nt pt tw a l ps))
    (Nat.le_of_not_gt (fun l => h.last a ms ps sv b' l pt))

end RangeH.Marks.Clock.Iteration
