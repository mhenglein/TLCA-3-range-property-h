import extension.GrowingSelection

/- The same program without the padding folds its arguments
   through finite eta expansions of I. For these particular
   expansions beta reduction alone reaches I. -/
namespace RangeH.Marks.Clock.Iteration
open Tm Frontier Guard

variable {x y f a u : Tm} {m n : Nat}

theorem iterRed (c m) : Red (iter c m) ident := by
  induction m with
  | zero => exact .refl _
  | succ m ih =>
    have h := unpad c (ap (wk (iter c m)) (v 0))
    have e : Red (ap ident (v 0)) (v 0) := .beta _ _
    exact (h.trans (((ih.mapRen Nat.succ).apL).trans e)).lam

theorem iterId (n) : Red (iter none n) ident := iterRed none n

inductive Simple : Tm → Prop where
  | var (i : Nat) : Simple (v i)
  | abs {x : Tm} : Simple x → Simple (lam x)
  | app {f x : Tm} : Neutral f → Simple f → Simple x → Simple (ap f x)
  | hold (n : Nat) {x : Tm} : Simple x → Simple (ap (iter none n) x)
  | pair (m : Nat) : Simple (dispatch none (iter none m))
  | run (n : Nat) : Simple (call none n)

theorem Simple.seedTerm : Simple (seed none) :=
  .abs (.abs (.abs (.app (.var _) (.var _) (.app (.var _) (.var _)
    (.app (.app (.app (.var _))) (.app (.app (.var _)) (.app (.var _) (.var _) (.var _)) (.var _))
      (.abs (.app (.var _) (.var _) (.var _))))))))

theorem Simple.iterTerm (n) : Simple (iter none n) := by
  cases n with
  | zero => exact .abs (.var _)
  | succ n =>
    have e : wk (iter none n) = iter none n := (iterClosed ..).weak _
    change Simple (lam (ap (wk (iter none n)) (v 0)))
    rw [e]
    exact .abs (.hold _ (.var _))

theorem Simple.sides (h : Simple (ap f x)) : Simple f ∧ Simple x := by
  cases h with
  | app _ h k => exact ⟨h,k⟩
  | hold _ h => exact ⟨iterTerm _,h⟩
  | pair => exact ⟨.hold _ seedTerm,seedTerm⟩
  | run => exact ⟨.pair _,iterTerm _⟩

theorem Simple.turn (h : Simple x) (p : Turn x y) : Simple y ∧ (IdentityCall x ∨ ∃ a, y = lam a) := by
  cases h with
  | var | abs => cases p
  | app e _ _ =>
    have k {x y} (d : Turn x y) (a : Neutral x) : False := by
      induction d with
      | beta => cases a with | app a => cases a
      | more _ _ i => cases a with | app a => exact i a
    exact (k p (.app e)).elim
  | @hold n x d =>
    refine ⟨?_,.inl ⟨_,_,rfl,(iterId n).eqH⟩⟩
    cases n with
    | zero =>
      cases (Turn.beta (v 0) x).unique p
      exact d
    | succ n =>
      cases (increment none n x).unique p
      exact .hold _ d
  | pair =>
    cases (openPair _ _).unique p
    exact ⟨.abs (.abs (.app (.var _) (.var _) (.app (.var _) (.var _)
      (.app (.app (.app (.var _))) (.app (.app (.var _)) (.app (.var _) (.var _) seedTerm) seedTerm)
        (.abs (.app (.var _) (.var _) (.var _))))))),.inr ⟨_,rfl⟩⟩
  | run =>
    cases (opens _ _).unique p
    exact ⟨.abs (.app (.var _) (.var _) (.hold _ (.run _))),.inr ⟨_,rfl⟩⟩

theorem Simple.inside (h : Simple x) (e : Inside x y) : Simple y := by
  induction e with
  | refl => exact h
  | left _ i => exact i.sides.1
  | right _ i => exact i.sides.2
  | under _ i => cases i with | abs d => exact d
  | next _ p i => exact (i.turn p).1

theorem Simple.last (h : Simple x) (p : Turns m x y) (d : ¬ IdentityCall y) (r : Turns n x u)
    (l : m < n) (e : Turn u a) : False := by
  induction p generalizing n with
  | nil =>
    cases r with
    | nil => cases l
    | next r k =>
      obtain ⟨_,rfl⟩ := (h.turn r).2.resolve_left d
      cases k with
      | nil => cases e
      | next z => cases z
  | next p _ i =>
    cases r with
    | nil => cases l
    | next r k =>
      cases p.unique r
      exact i (h.turn p).1 d k (Nat.lt_of_succ_lt_succ l)

theorem small : ChainBound (call none 0) := by
  refine ⟨0,?_⟩
  rintro a p _ f s ⟨r,d⟩
  have g := (Simple.run 0).inside p
  obtain ⟨u,_,i⟩ := r.source 0 (by decide)
  obtain ⟨v,_,j⟩ := r.source 1 (by decide)
  obtain ⟨b,h⟩ := r.order
  have z := h 0 1 (by decide) (by decide)
  cases b with
  | true => exact g.last u (d 0 (by decide)) v z j
  | false => exact g.last v (d 1 (by decide)) u z i

theorem remove (c) : Red (call c 0) (call none 0) :=
  (((Red.refl _).ap (seedRed c)).ap (seedRed c)).apL

theorem noTie (c) : ¬ Tied (call c 0) := fun h => (h.congr (remove c).eqH).noBound small

theorem examples (b) :
    Closed (call (some b) 0) ∧ ¬ ActiveBound (call (some b) 0) ∧ ¬ Tied (call (some b) 0) :=
  ⟨callClosed ..,noBound _,noTie _⟩

theorem callRed (c n) : Red (call c n) (call none 0) :=
  (((iterRed c (n-1)).ap (seedRed c)).ap (seedRed c)).ap (iterRed c n)

theorem rowClass (b n) : Red (row (some b) n) (call none 0) ∧ ¬ Tied (row (some b) n) := by
  have p := (done b n (call (some b) (n+1))).red.trans (callRed _ _)
  exact ⟨p,fun h => noTie none (h.congr p.eqH)⟩

end RangeH.Marks.Clock.Iteration
