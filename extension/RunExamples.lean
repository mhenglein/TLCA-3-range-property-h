import extension.NestedRuns

/- Two beta-equivalent generators. The identity version has
   unbounded complete runs but a bound of one on selected events.
   The erasing version has arbitrarily long proper ordered runs. -/
namespace RangeH.Marks.Clock
namespace Towers
open Tm Guard Frontier

def wrap (b : Bool) (x : Tm) := if b then ap ident x else ap (lam (wk x)) ident
def seed (b : Bool) := lam (lam (lam (ap (v 0) (ap (ap (v 2) (v 2)) (wrap b (v 1))))))
def call (b x) := ap (ap (seed b) (seed b)) x
def start (b) := call b ident

def tower (b : Bool) : Nat → Tm
  | 0 => ident
  | n+1 => wrap b (tower b n)

variable {b : Bool} {x y a f u : Tm} {m n i : Nat}

theorem closed (b) : Closed (start b) := by
  cases b <;> simp [Closed,start,call,seed,wrap,ident,wk,ren,Bdd]

theorem fires (b x) : Turn (wrap b x) x := by
  cases b with
  | true => exact .beta _ _
  | false => have e := Turn.beta (wk x) ident
             rw [inst_wk] at e
             exact e

theorem opens (b x) : Turn (call b x) (lam (ap (v 0) (call b (wrap b (wk x))))) := by
  cases b <;> exact .more (.beta _ _) (.beta _ _)

theorem fixed (b n) : Closed (tower b n) := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    cases b with
    | true => exact ⟨Nat.zero_lt_succ _,ih⟩
    | false =>
      have c : Bdd 1 (wk (tower false n)) := ih.mapRen (fun _ e => by omega)
      exact ⟨c,Nat.zero_lt_succ _⟩

theorem inside (b n) : Inside (start b) (tower b n) := by
  suffices h : Inside (start b) (call b (tower b n)) from h.right
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have t := (ih.next (opens _ _)).under.right
    rw [show wk (tower b n) = _ from (fixed b n).weak Nat.succ] at t
    exact t

theorem run (b n) : Complete n (tower b n) ident := by
  refine ⟨?_,fun _ t => by cases t⟩
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .next (fires _ _) ih

theorem same : H (start true) (start false) := by
  have d : H (seed true) (seed false) :=
    .abs (.abs (.abs (.app (.refl _) (.app (.refl _)
      ((fires true _).red.eqH.trans (fires false _).red.eqH.symm)))))
  exact .app (.app d d) (.refl _)

/-- The syntax reachable on the identity side. -/
inductive Good : Tm → Prop where
  | var (i : Nat) : Good (v i)
  | abs {x : Tm} : Good x → Good (lam x)
  | app {f x : Tm} : Neutral f → Good f → Good x → Good (ap f x)
  | keep {x : Tm} : Good x → Good (ap ident x)
  | self : Good (ap (seed true) (seed true))
  | recur {x : Tm} : Good x → Good (call true x)

theorem Good.seedTerm : Good (seed true) :=
  .abs (.abs (.abs (.app (.var _) (.var _)
    (.app (.app (.var _)) (.app (.var _) (.var _) (.var _)) (.keep (.var _))))))

theorem Good.children (h : Good (ap f x)) : Good f ∧ Good x := by
  cases h with
  | app _ h k => exact ⟨h,k⟩
  | keep h => exact ⟨.abs (.var _),h⟩
  | self => exact ⟨seedTerm,seedTerm⟩
  | recur h => exact ⟨.self,h⟩

theorem Good.rename (h : Good x) (r) : Good (ren r x) := by
  induction h generalizing r with
  | var => exact .var _
  | abs _ i => exact .abs (i _)
  | app e _ _ i j =>
    have p {t} (e : Neutral t) : Neutral (ren r t) := by
      induction e with
      | var => exact .var _
      | app _ i => exact .app i
    exact .app (p e) (i r) (j r)
  | keep _ i => exact .keep (i _)
  | self => exact .self
  | recur _ i => exact .recur (i _)

theorem Good.next (h : Good x) (p : Turn x y) : Good y ∧ (IdentityCall x ∨ ∃ a, y = lam a) := by
  cases h with
  | var | abs => cases p
  | app e _ _ =>
    have k {x y} (d : Turn x y) (a : Neutral x) : False := by
      induction d with
      | beta => cases a with | app a => cases a
      | more _ _ i => cases a with | app a => exact i a
    exact (k p (.app e)).elim
  | keep d =>
    cases (fires true _).unique p
    exact ⟨d,.inl ⟨_,_,rfl,.refl _⟩⟩
  | self =>
    cases (Turn.beta _ _).unique p
    exact ⟨.abs (.abs (.app (.var _) (.var _) (.recur (.keep (.var _))))),.inr ⟨_,rfl⟩⟩
  | recur d =>
    cases (opens true _).unique p
    exact ⟨.abs (.app (.var _) (.var _) (.recur (.keep (d.rename _)))),.inr ⟨_,rfl⟩⟩

theorem Good.inside (h : Good x) (e : Inside x y) : Good y := by
  induction e with
  | refl => exact h
  | left _ i => exact i.children.1
  | right _ i => exact i.children.2
  | under _ i => cases i with | abs d => exact d
  | next _ p i => exact (i.next p).1

theorem Good.last (h : Good x) (p : Turns m x y) (d : ¬ IdentityCall y) (r : Turns n x u)
    (l : m < n) (e : Turn u a) : False := by
  induction p generalizing n with
  | nil =>
    cases r with
    | nil => cases l
    | next r k =>
      obtain ⟨_,rfl⟩ := (h.next r).2.resolve_left d
      cases k with
      | nil => cases e
      | next z => cases z
  | next p _ i =>
    cases r with
    | nil => cases l
    | next r k =>
      cases p.unique r
      exact i (h.next p).1 d k (Nat.lt_of_succ_lt_succ l)

theorem bounded : ChainBound (start true) := by
  refine ⟨0,?_⟩
  rintro a p _ f s ⟨r,d⟩
  have g := (Good.recur (.abs (.var 0))).inside p
  obtain ⟨u,_,i⟩ := r.source 0 (by decide)
  obtain ⟨v,_,j⟩ := r.source 1 (by decide)
  obtain ⟨b,h⟩ := r.order
  have z := h 0 1 (by decide) (by decide)
  cases b with
  | true => exact g.last u (d 0 (by decide)) v z j
  | false => exact g.last v (d 1 (by decide)) u z i

theorem many (b n) : ∃ t, Inside (start b) t ∧ Sol t ∧ Complete n t ident :=
  ⟨_,inside b n,sol_ident.back (run b n).1.red,run b n⟩

theorem prefixTower (l : i ≤ n) :
    Turns i (tower b (n+1)) (tower b (n-i+1)) := by
  induction i generalizing n with
  | zero => exact .nil _
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_sub_succ]
      exact .next (fires _ _) (ih (Nat.le_of_succ_le_succ l))

theorem ordered (m n) : Parts (tower false (m+1)) (tower false (n+1)) := by
  have e := (run false m).1.red.eqH.trans (run false n).1.red.eqH.symm
  exact Parts.apps.mpr ⟨.eq (.abs (e.mapRen Nat.succ)),.eq (.refl _)⟩

theorem proper (n) : ¬ IdentityCall (tower false (n+1)) := by
  rintro ⟨_,_,e,l⟩
  cases e
  obtain ⟨_,h,p⟩ := Guard.splitLam (identityIff.mp l)
  cases h
  have s := p.bdd (show Closed (wk (tower false n)) from
    (fixed false n).mapRen (fun _ e => by omega))
  exact Nat.lt_irrefl _ s

theorem unbounded : ¬ ChainBound (start false) := by
  rintro ⟨k,h⟩
  apply h _ (inside false (k+1+1)) (sol_ident.back (run false _).1.red)
    id (fun i => tower false (k+1-i+1))
  refine ⟨⟨⟨true,fun _ _ l _ => l⟩,?_,fun _ _ _ _ => ordered _ _⟩,fun _ _ => proper _⟩
  intro i l
  exact ⟨prefixTower l,_,fires _ _⟩

end Towers

end RangeH.Marks.Clock
