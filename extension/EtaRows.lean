import extension.DemandCalls

/- Starting with V = λb k.k b, add one application under a
   binder in each recursive call. Each operator reduces to V.
   Applying the result to I recovers the entire argument. -/
namespace RangeH.Marks.Clock.EtaRows
open Tm Frontier Guard

def V := lam (lam (ap (v 0) (v 1)))

def iter : Nat → Tm
  | 0 => V
  | n+1 => lam (ap (wk (iter n)) (v 0))

def seed := lam (lam (lam (ap (ap (v 0) ident)
  (ap (v 1) (ap (ap (v 2) (v 2)) (lam (ap (v 2) (v 0))))))))
def call (n) := ap (ap seed seed) (iter n)
def row (n) := ap (iter n) (call (n+1))
def entry (n i) := ap (iter (n-i)) (call (n+1))
def out (n) := lam (ap (ap (v 0) ident) (row n))
def result (n) := lam (ap (v 0) (call (n+1)))

variable {n m i k : Nat} {x y : Tm}

theorem iterClosed (n) : Closed (iter n) := by
  induction n with
  | zero => simp [iter,V,Closed,Bdd]
  | succ n h => exact ⟨h.mapRen (fun _ d => by omega),Nat.zero_lt_succ _⟩

theorem seedClosed : Closed seed := by simp [Closed,Bdd,seed,ident]

theorem callClosed (n) : Closed (call n) := ⟨⟨seedClosed,seedClosed⟩,iterClosed n⟩

theorem rowClosed (n) : Closed (row n) := ⟨iterClosed n,callClosed _⟩

theorem iterRed (n) : Red (iter n) V := by
  induction n with
  | zero => exact .refl _
  | succ n h =>
    have step : Red (ap (wk V) (v 0)) (lam (ap (v 0) (v 1))) := .beta _ _
    exact (((h.mapRen Nat.succ).apL).trans step).lam

theorem increment (n x) : Turn (ap (iter (n+1)) x) (ap (iter n) x) := by
  have h := Turn.beta (ap (wk (iter n)) (v 0)) x
  unfold inst at h
  rw [sub,← inst,inst_wk] at h
  exact h

theorem peel (h : i ≤ n) (x) : Turns i (ap (iter n) x) (ap (iter (n-i)) x) := by
  induction i generalizing n with
  | zero => exact .nil _
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_sub_succ]
      exact .next (increment ..) (ih (by omega))

theorem opens (n) : Turn (call n) (out n) := by
  let body := lam (ap (ap (v 0) ident)
    (ap (v 1) (ap (ap seed seed) (lam (ap (v 2) (v 0))))))
  have h : Turn (ap seed seed) (lam body) := .beta _ _
  have a : wk (iter n) = iter n := (iterClosed n).weak _
  have z : inst body (iter n) = out n := by
    change lam (ap (ap (v 0) ident)
      (ap (wk (iter n)) (ap (ap seed seed) (lam (ap (wk (wk (iter n))) (v 0)))))) = _
    rw [a]
    rfl
  exact .more h (z ▸ Turn.beta body (iter n))

theorem finish (n) : Complete (n+1) (row n) (result n) := by
  have h := peel (Nat.le_refl n) (call (n+1))
  rw [Nat.sub_self] at h
  have z : Turn (ap (iter 0) (call (n+1))) (result n) := by
    have e : wk (call (n+1)) = call (n+1) := (callClosed _).weak _
    have g := Turn.beta (lam (ap (v 0) (v 1))) (call (n+1))
    change Turn _ (lam (ap (v 0) (wk (call (n+1))))) at g
    rw [e] at g
    exact g
  have t := Iteration.thenTurns h (Turns.next z (.nil _))
  rw [Nat.add_comm 1 n] at t
  exact ⟨t,fun _ u => by cases u⟩

theorem live (n) : Sol (call n) :=
  Sol.back (.under (.app (.app (.var _ _)))) (opens n).red

theorem rowLive (n) : Sol (row n) :=
  Sol.back (.under (.app (.var _ _))) (finish n).1.red

theorem visit (h : Inside x (row n)) (l : n ≤ m) : Inside x (row m) := by
  induction l with
  | refl => exact h
  | step _ ih => exact ((((finish _).1.inside ih).under.right).next (opens _)).under.right

theorem enters (n) : Inside (call 0) (row n) :=
  visit ((Inside.refl _).next (opens 0)).under.right (Nat.zero_le n)

theorem notId (n) : ¬ H (iter n) ident := by
  intro h
  obtain ⟨_,l,q⟩ := splitLam (identityIff.mp ((iterRed n).eqH.symm.trans h))
  cases l
  obtain ⟨_,e,_⟩ := splitLam q
  cases e

theorem recover (n x) : Red (ap (ap (iter n) x) ident) x := by
  have step := Red.beta (ap (v 0) (wk x)) ident
  change Red _ (ap ident (inst (wk x) ident)) at step
  rw [inst_wk] at step
  exact (iterRed n).apL.apL.trans
    ((Red.beta (lam (ap (v 0) (v 1))) x).apL.trans (step.trans (.beta _ _)))

theorem required (n i) : Required (entry n i) := by
  refine ⟨_,_,rfl,notId _,?_⟩
  intro p
  have h := (recover (n-i) bot).eqH.symm.trans
    ((H.app p.eqH (.refl ident)).trans (recover (n-i) (call (n+1))).eqH)
  exact not_sol_bot (h.symm.sol (live _))

theorem entries (n i j) : Parts (entry n i) (entry n j) :=
  Parts.apps.mpr ⟨.eq ((iterRed _).eqH.trans (iterRed _).eqH.symm),.eq (.refl _)⟩

theorem used (n i) : Uses (entry n i) := by
  have aux {b a : Tm} (w : Required (ap (lam b) a)) : Uses (ap (lam b) a) := by
    refine ⟨_,_,_,_,rfl,.nil _,?_⟩
    rintro u rfl
    obtain ⟨_,_,e,_,k⟩ := w
    cases e
    exact k (ignore (.refl _))
  have w := required n i
  unfold entry at w ⊢
  generalize n-i = j at w ⊢
  cases j <;> exact aux w

theorem rowActive (h : k+k ≤ n) : ActiveRun k (row n) id (entry n) := by
  refine ⟨⟨⟨⟨true,fun _ _ e _ => e⟩,?_,fun _ _ _ _ => entries ..⟩,?_⟩,.inl (used ..)⟩
  · intro i l
    refine ⟨peel (Nat.le_trans l h) _,?_⟩
    unfold entry
    cases n-i with
    | zero => exact ⟨_,.beta _ _⟩
    | succ j => exact ⟨_,increment j _⟩
  · rintro i _ ⟨_,_,e,h⟩
    cases e
    exact notId _ h

theorem rowDemand (k n) : DemandRow k 0 (entry n) (fun i => entry n (k+i)) :=
  ⟨fun _ _ => ⟨.here ..,required ..⟩,fun _ _ => entries ..⟩

end RangeH.Marks.Clock.EtaRows
