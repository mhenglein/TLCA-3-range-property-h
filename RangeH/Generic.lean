import RangeH.Head
/- A structural relation modulo unsolvables. In its one-sided version it
   permits replacing any unsolvable by an arbitrary term. -/
namespace RangeH
open Tm

inductive Shape (both : Bool) : Tm → Tm → Prop where
  | var (i) : Shape both (v i) (v i)
  | app {f g a b} : Shape both f g → Shape both a b → Shape both (ap f a) (ap g b)
  | abs {a b} : Shape both a b → Shape both (lam a) (lam b)
  | erase {a b} : (¬ Sol a) → (both = true → ¬ Sol b) → Shape both a b

abbrev Twin := Shape true
abbrev Approx := Shape false

variable {k : Bool} {a b c : Tm}

theorem Shape.refl (k : Bool) (a : Tm) : Shape k a a := by
  induction a with
  | v i => exact .var i
  | ap _ _ h g => exact .app h g
  | lam _ h => exact .abs h

theorem Sol.pullRen {r : Nat → Nat} (h : Sol (ren r a)) : Sol a := by
  rw [← sub_id (ren r a), sub_ren] at h
  exact Sol.pull h

theorem Shape.mapRen (p : Shape k a b) (r) : Shape k (ren r a) (ren r b) := by
  induction p generalizing r with
  | var => exact .var _
  | app _ _ h g => exact .app (h _) (g _)
  | abs _ h => exact .abs (h _)
  | erase h g => exact .erase (fun x => h (Sol.pullRen x)) (fun e x => g e (Sol.pullRen x))

theorem Shape.mapSub (p : Shape k a b) {s r : Env} (hs : ∀ i, Shape k (s i) (r i)) :
    Shape k (sub s a) (sub r b) := by
  induction p generalizing s r with
  | var i => exact hs i
  | app _ _ h g => exact .app (h hs) (g hs)
  | abs _ h =>
    apply Shape.abs
    apply h (s := up s) (r := up r)
    intro i
    cases i with
    | zero => exact .var 0
    | succ i => exact (hs i).mapRen Nat.succ
  | erase h g => exact .erase (fun x => h (Sol.pull x)) (fun e x => g e (Sol.pull x))

theorem Shape.plug (p : Shape k a b) {x y} (q : Shape k x y) :
    Shape k (inst a x) (inst b y) := by
  apply p.mapSub
  intro i
  cases i with
  | zero => exact q
  | succ i => exact .var i

theorem Shape.eval {xs ys} (p : Shape k a b) (q : Stack (Shape k) xs ys)
    (ha : Eval a xs) : Eval b ys := by
  induction ha generalizing b ys with
  | var i xs =>
    cases p with
    | var => exact .var _ _
    | erase h _ => exact (h (.var i [])).elim
  | app h ih =>
    cases p with
    | app f x => exact ih f (.cons x q) |> Eval.app
    | erase g _ => exact (g (Eval.app h).sol).elim
  | pop h ih =>
    cases p with
    | abs f =>
      cases q with
      | cons x q => exact .pop (ih (f.plug x) q)
    | erase g _ => exact (g (Eval.pop h).sol).elim
  | under h ih =>
    cases p with
    | abs f =>
      cases q
      exact .under (ih f .nil)
    | erase g _ => exact (g (.under h)).elim

theorem Shape.sol (p : Shape k a b) (ha : Sol a) : Sol b := p.eval .nil ha

theorem Twin.flip (h : Twin a b) : Twin b a := by
  induction h with
  | var => exact .var _
  | app _ _ p q => exact .app p q
  | abs _ p => exact .abs p
  | erase h g => exact .erase (g rfl) (fun _ => h)

theorem Twin.eqSol (h : Twin a b) : Sol a ↔ Sol b := ⟨h.sol,h.flip.sol⟩

theorem Twin.trans (h : Twin a b) (g : Twin b c) : Twin a c := by
  induction h generalizing c with
  | erase h k => exact .erase h (fun _ x => k rfl (g.flip.sol x))
  | var => exact g
  | app p q ih ik =>
    cases g with
    | app f x => exact .app (ih f) (ik x)
    | erase n m => exact .erase (fun h => n ((Shape.app p q).sol h)) m
  | abs p ih =>
    cases g with
    | abs f => exact .abs (ih f)
    | erase n m => exact .erase (fun h => n ((Shape.abs p).sol h)) m

theorem Sol.left {f x} (h : Sol (ap f x)) : Sol f := by
  cases h with
  | app h => exact h.sol

/-- A reduction can be copied up to replacement of unsolvable subterms.
   In the root contraction case the function cannot have been erased
   if the whole application was solvable. -/
theorem Twin.copyPar {d} (h : Twin a b) (r : Par a d) : ∃ e, Par b e ∧ Twin d e := by
  induction r generalizing b with
  | var => exact ⟨_,.refl _,h⟩
  | @lam s t p ih =>
    cases h with
    | abs h =>
      obtain ⟨_,k,z⟩ := ih h
      exact ⟨_,.lam k,.abs z⟩
    | erase n m => exact ⟨_,.refl _,.erase (fun x => n (x.back (Par.lam p).red)) m⟩
  | @ap f g x y p q ih ik =>
    cases h with
    | app hf hx =>
      obtain ⟨_,k,z⟩ := ih hf
      obtain ⟨_,l,w⟩ := ik hx
      exact ⟨_,.ap k l,.app z w⟩
    | erase n m => exact ⟨_,.refl _,.erase (fun x => n (x.back (Par.ap p q).red)) m⟩
  | @beta s t x y p q ih ik =>
    by_cases hs : Sol (ap (lam s) x)
    · cases h with
      | erase n _ => exact (n hs).elim
      | app hf hx =>
        cases hf with
        | erase n _ => exact (n hs.left).elim
        | abs h =>
          obtain ⟨_,k,z⟩ := ih h
          obtain ⟨_,l,w⟩ := ik hx
          exact ⟨_,.beta k l,z.plug w⟩
    · exact ⟨_,.refl _,.erase (fun u => hs (u.back (Par.beta p q).red))
        (fun _ u => hs (h.flip.sol u))⟩

theorem Twin.copy {d} (h : Twin a b) (r : Red a d) : ∃ e, Red b e ∧ Twin d e := by
  induction r generalizing b with
  | refl => exact ⟨_,.refl _,h⟩
  | step p _ ih =>
    obtain ⟨_,q,j⟩ := h.copyPar p
    obtain ⟨_,s,k⟩ := ih j
    exact ⟨_,.step q s,k⟩

end RangeH
