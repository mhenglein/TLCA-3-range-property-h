import extension.Offset

/- Work down from a fork, retaining the actual middle term of
   the structural interval. As soon as just one of the last
   erasures is at the root we have reached the operator test. -/
namespace RangeH.Marks.Thunk
open Tm Frontier Guard Clock
open Clock.Rule

variable {t u f g h a b x y z w : Tm}

private theorem paired (p : returns.Path x (wrap ident t))
    (q : returns.Path x (wrap ident u)) (s : Sol x) :
    ∃ y, returns.Path y t ∧ returns.Path y u := by
  obtain ⟨_,h⟩ := p.liftTurn s (wrapTurn _ _)
  exact ⟨_,pullTurn p (wrapTurn _ _) h,pullTurn q (wrapTurn _ _) h⟩

private theorem bodies (p : returns.Path x (lam t))
    (q : returns.Path x (lam u)) (s : Sol x) :
    ∃ y, returns.Path y t ∧ returns.Path y u := by
  have terminal (t) : Complete 0 (lam t) (lam t) := ⟨.nil _,by intro _ e; cases e⟩
  obtain ⟨_,_,e⟩ := completeExists s
  obtain ⟨_,rfl,l⟩ := toLam (p.project s e (terminal _)) e.2 (s.fwd e.1.red)
  exact ⟨_,l,(q.project s e (terminal _)).atLam⟩

private theorem off (p : returns.Path x (wrap ident t)) (q : returns.Path x (ap u b))
    (k : Trim ident t (ap g ident)) :
    ∃ a, Ahead a u ∧ Trim ident a g ∧ Sol b := by
  obtain ⟨_,_,rfl,f,i⟩ := toApp p
  obtain ⟨_,_,eq,h,j⟩ := toApp q
  cases eq
  obtain ⟨n,a,rfl,l⟩ := k.atMarker
  exact ⟨_,⟨_,n,f,h⟩,l,sol_ident.back (i.idAcross j).red⟩

private theorem low (d : Test) (p : returns.Path x (wrap ident t))
    (q : returns.Path x (ap u b)) (k : Trim ident t (ap g ident))
    (l : Trim ident u h)
    (sg : Plain (ap g ident)) (sh : Plain (ap h a)) (s : Sol (ap g ident))
    (i : Approx (ap g ident) y) (j : Approx y (ap h a)) : H (ap g ident) y := by
  have e := approxTrans i j
  cases e with
  | erase t => exact (t s).elim
  | app _ w =>
    cases NormalTest.full (.abs (.var _)) w
    obtain ⟨_,o,r,_⟩ := off p q k
    exact d.site (.inl o) r l sg sh s i j

private theorem high (d : Test) (p : returns.Path x (ap u b))
    (q : returns.Path x (wrap ident t)) (k : Trim ident u g) (m : Trim ident b a)
    (l : Trim ident t (ap h ident))
    (sg : Plain (ap g a)) (sh : Plain (ap h ident)) (s : Sol (ap g a))
    (i : Approx (ap g a) y) (j : Approx y (ap h ident)) : H (ap g a) y := by
  have e := approxTrans i j
  cases e with
  | erase t => exact (t s).elim
  | app _ w =>
    obtain ⟨_,o,r,v⟩ := off q p l
    cases belowId w (v.fwd m.par.red)
    exact d.site (.inr o) k r sg sh s i j

private theorem larger (t : Tm) : weight t < weight (wrap ident t) := by
  have same (b r) : weight (ren r b) = weight b := by
    induction b generalizing r with
    | v => rfl
    | lam _ ih => rw [ren,weight,weight,ih]
    | ap _ _ ih ik => rw [ren,weight,weight,ih,ik]
  rw [wrap,weight,delay,weight,wk,same]
  omega

theorem Test.collapse (d : Test) (p : returns.Path x t) (q : returns.Path x u)
    (k : Trim ident t z) (l : Trim ident u w) (a : Plain z) (b : Plain w)
    (i : Approx z y) (j : Approx y w) : H z y := by
  generalize sz : weight t + weight u = n
  induction n using Nat.strongRecOn generalizing x t u z y w with
  | ind n ih =>
    have rz := p.red.trans k.par.red
    have rw := q.red.trans l.par.red
    by_cases s : Sol z
    · have sx := s.back rz
      have sy := i.sol s
      have shape := approxTrans i j
      cases k with
      | var =>
        cases i with
        | erase e => exact (e s).elim
        | var => exact .refl _
      | abs k =>
        cases shape with
        | erase e => exact (e s).elim
        | abs =>
          cases l with | abs l =>
          obtain ⟨_,f,g⟩ := bodies p q sx
          cases i with
          | erase e => exact (e s).elim
          | abs i =>
            cases j with
            | erase e => exact (e sy).elim
            | abs j =>
              rw [weight,weight] at sz
              exact .abs (ih _ (by omega) f g k l a.body b.body i j rfl)
      | app k m =>
        cases shape with
        | erase e => exact (e s).elim
        | app =>
          cases l with
          | drop l => exact high d p q k m l a b s i j
          | app l v =>
            obtain ⟨_,_,rfl,f,r⟩ := toApp p
            obtain ⟨_,_,eq,g,h⟩ := toApp q
            cases eq
            cases i with
            | erase e => exact (e s).elim
            | app i c =>
              cases j with
              | erase e => exact (e sy).elim
              | app j e =>
                rw [weight,weight] at sz
                exact .app (ih _ (by omega) f g k l a.sides.1 b.sides.1 i j rfl)
                  (ih _ (by omega) r h m v a.sides.2 b.sides.2 c e rfl)
      | drop k =>
        cases shape with
        | erase e => exact (e s).elim
        | app =>
          cases l with
          | app l => exact low d p q k l a b s i j
          | drop l =>
            obtain ⟨_,f,g⟩ := paired p q sx
            exact ih _ (sz ▸ Nat.add_lt_add (larger _) (larger _)) f g k l a b i j rfl
    exact (H.toBot s).trans (H.toBot (fun h => s (((j.sol h).back rw).fwd rz))).symm

theorem operatorCriterion : AntisymmetricH ↔ Test := by
  refine ⟨testOf,?_⟩
  intro d
  apply betaCriterion.mpr
  intro a x y z _ _ _ p q _ _ i j
  have c : Closed ident := Nat.zero_lt_succ _
  obtain ⟨_,p,k⟩ := simulate c p
  obtain ⟨_,q,l⟩ := simulate c q
  exact (equality c).mp (d.collapse p.returns q.returns k l (plain _) (plain _)
    (shape _ i) (shape _ j))

end RangeH.Marks.Thunk
