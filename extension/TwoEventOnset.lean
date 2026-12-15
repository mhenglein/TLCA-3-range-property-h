import extension.TwoEventColours
import extension.TwoEventSwitch

/- Work with the actual pair of classes in the original test and
   with two readings of the same open list at the designated input. -/
namespace RangeH.Marks.Clock.TwoEvent.Absorb
open Tm Frontier FixedOperator

variable {x y z a b t u d m l r f g : Tm} {s q : Env}

def Threshold (a b : Tm) (s : Env) (x y t : Tm) :=
  ∃ n, Chain a b s n x ∧ (∀ k, Chain a b s k x → k ≤ n) ∧
    ∀ ps, Serial y ps t → ∃ c ∈ ps, Jump a b s n c

private theorem readCall (r : Red a (lam b)) :
    H (ap D a) (sub supply b) :=
  (H.beta (ap (v 0) ident) a).trans (r.apL.eqH.trans (H.beta _ _))

private theorem atSlices (p : Move supply y supply x) (i : Approx x m) (j : Approx m t)
    (g : Red a (lam x)) (k : Red z (lam m)) (v : Red y t)
    (bad : ¬ H (ap D a) (ap D z)) :
    Threshold (ap D a) (ap D z) supply x y t := by
  have e := (readCall g).symm
  exact onset p i j e (readCall k).symm
    ((v.eqH.uniform supply).symm.trans (p.eq.trans e)) bad

theorem forward (s : Sol (ap D a)) (m : Turns 2 (ap D a) (ap D b))
    (p : Red a l) (q : Red b r) (i : Approx l z) (j : Approx z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    ∃ v w x y u, Input v ∧ Red a (lam (inst w v)) ∧ Red b (lam (right w)) ∧
      Red (inst w v) x ∧ Red z (lam u) ∧ Red (right w) y ∧ Approx x u ∧ Approx u y ∧
      Threshold (ap D a) (ap D z) supply x (right w) y := by
  obtain ⟨v,w,x,y,u,h,la,lb,f,k,g,t,e⟩ := TwoEvent.slices s m p q i j
  exact ⟨_,_,_,_,_,h,la,lb,f,k,g,t,e,
    atSlices ((diagonalMoves w h).1.trans (.carry (.red f))) t e (la.trans f.lam) k g bad⟩

theorem backward (s : Sol (ap D a)) (m : Turns 2 (ap D b) (ap D a))
    (p : Red a l) (q : Red b r) (i : Approx l z) (j : Approx z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    ∃ v w x y u, Input v ∧ Red a (lam (right w)) ∧ Red b (lam (inst w v)) ∧
      Red (right w) x ∧ Red z (lam u) ∧ Red (inst w v) y ∧ Approx x u ∧ Approx u y ∧
      Threshold (ap D a) (ap D z) supply x (inst w v) y := by
  obtain ⟨v,w,x,y,u,h,la,lb,f,k,g,t,e,_⟩ := Sites.backward s m p q i j bad
  exact ⟨_,_,_,_,_,h,la,lb,f,k,g,t,e,
    atSlices ((diagonalMoves w h).2.trans (.carry (.red f))) t e (la.trans f.lam) k g bad⟩

def zero := push bot v

private theorem outside (c : Closed f) (t : Tm) :
    sub (push t v) (ap f (v 0)) = ap f t := by rw [sub,c.fixed]; rfl

private theorem lower (c : Closed f) (p : Red (ap f ident) l) (q : Red (ap f (v 0)) r)
    (i : Approx l r) : Approx l (inst r bot) ∧ Approx (inst r bot) r := by
  have cl : Closed l := p.bdd ⟨c,ci⟩
  have h := i.mapSub (s := push bot v) (r := push bot v) (fun _ => .refl _ _)
  rw [cl.fixed] at h
  have k : Bdd 1 r := q.bdd ⟨by simpa using (c.mapRen (m := 1) (r := id) (fun _ v => by omega)),
      Nat.zero_lt_succ _⟩
  have u := (Shape.refl false r).mapSub (s := zero) (r := push (v 0) v)
    (by intro i; cases i with
        | zero => exact blank _
        | succ i => exact .var _)
  rw [k.fix (s := push (v 0) v) (by intro i g; cases i <;> first | rfl | omega)] at u
  exact ⟨h,u⟩

theorem both (c : Closed f) (p : Red (ap f ident) l) (q : Red (ap f (v 0)) r)
    (i : Approx l r) (d : ¬ H (ap f ident) (ap f bot)) :
    Threshold (ap f ident) (ap f bot) supply l (ap f (v 0)) r ∧
    Threshold (ap f bot) (ap f ident) zero (ap f (v 0)) (ap f (v 0)) r := by
  have cl : Closed l := p.bdd ⟨c,ci⟩
  have w : Red (ap f bot) (inst r bot) := by
    have h := q.mapSub (s := zero) (r := zero) (fun _ => .refl _)
    rw [zero,outside c] at h
    exact h
  have cr : Closed (inst r bot) := w.bdd ⟨c,co⟩
  have l0 : H (sub zero (ap f (v 0))) (ap f bot) := by rw [zero,outside c]; exact .refl _
  have l1 : H (sub supply (ap f (v 0))) (ap f ident) := by rw [supply,outside c]; exact .refl _
  have sl : H (sub supply l) (ap f ident) := by rw [cl.fixed]; exact p.eqH.symm
  have zl : H (sub zero l) (ap f ident) := by rw [cl.fixed]; exact p.eqH.symm
  have sr : H (sub supply (inst r bot)) (ap f bot) := by rw [cr.fixed]; exact w.eqH.symm
  obtain ⟨j,k⟩ := lower c p q i
  have h (a : Tm) (ca : Closed a) : Move (push a v) (ap f (v 0)) (push a v) (ap f a) :=
    .app (.carry (.red (.refl _))) (.atom (Atom.var ..) (by rw [ca.fixed]; exact .refl _))
  constructor
  · exact onset ((h ident ci).trans (.carry (.red p))) j k sl sr
      ((q.eqH.uniform supply).symm.trans l1) d
  have left : Approx (ap f bot) (ap f ident) := .app (.refl _ _) (blank _)
  obtain ⟨ss,e⟩ := redPlan p
  have a := planApprox ss left
  rw [e] at a
  have m := (h bot co).trans (Move.carry (s := zero) (.red (planRed ss _)))
  obtain ⟨n,v,g⟩ := peak l0 (fun e => d e.symm)
  refine ⟨_,v,g,fun ps t => first t (fun z => Nat.not_succ_le_self _ (g _ z)) ?_⟩
  exact .pair (v.move m) a zl i ((q.eqH.uniform zero).symm.trans l0)

end RangeH.Marks.Clock.TwoEvent.Absorb
