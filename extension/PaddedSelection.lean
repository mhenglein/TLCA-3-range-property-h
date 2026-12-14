import extension.PaddedMasks

/- In each selected row the last argument is padded by one more
   identity application at each turn. Even on a fresh input the
   next turn therefore fails the literal forwarding test. -/
namespace RangeH.Marks.Clock.PaddedRows
open Tm Frontier

variable {n i k : Nat}

theorem notId (n) : ¬ H (iter n) ident :=
  fun h => EtaRows.notId 0 ((iterRed n).eqH.symm.trans h)

theorem recover (n x) : Red (ap (ap (iter n) x) ident) x :=
  (iterRed n).apL.apL.trans (EtaRows.recover 0 x)

theorem required (n i) : Required (entry n i) := by
  refine ⟨_,_,rfl,notId _,?_⟩
  intro p
  let x := trail i (call (n+1))
  have h := (recover (n-i) bot).eqH.symm.trans
    ((H.app p.eqH (.refl ident)).trans (recover (n-i) x).eqH)
  exact not_sol_bot (h.symm.sol ((live _).back (trailRed i _)))

theorem entries (n i j) : Parts (entry n i) (entry n j) :=
  Parts.apps.mpr ⟨.eq ((iterRed _).eqH.trans (iterRed _).eqH.symm),
    .eq ((trailRed i _).eqH.trans (trailRed j _).eqH.symm)⟩

theorem used (n i) : Uses (entry n i) := by
  have w := required n i
  have form (j) : ∃ b, iter j = lam b := by cases j <;> exact ⟨_,rfl⟩
  obtain ⟨b,d⟩ := form (n-i)
  refine ⟨_,_,_,_,rfl,by rw [d]; exact .nil _,?_⟩
  rintro u rfl
  obtain ⟨_,_,e,_,k⟩ := w
  cases e
  exact k (ignore (by rw [d]; exact .refl _))

theorem rowActive (l : k+k ≤ n) : ActiveRun k (row n) id (entry n) := by
  refine ⟨⟨⟨⟨true,fun _ _ e _ => e⟩,?_,fun _ _ _ _ => entries ..⟩,?_⟩,.inl (used ..)⟩
  · intro i h
    refine ⟨peel (Nat.le_trans h l) _,?_⟩
    unfold entry
    cases n-i with
    | zero => exact ⟨_,.beta _ _⟩
    | succ j => exact ⟨_,wrapTurn _ _⟩
  · rintro i _ ⟨_,_,e,h⟩
    cases e
    exact notId _ h

theorem rowDemand (k n) : DemandRow k 0 (entry n) (fun i => entry n (k+i)) :=
  ⟨fun _ _ => ⟨.here ..,required ..⟩,fun _ _ => entries ..⟩

theorem noLiteral (n x) : ¬ Forwards 1 (ap (iter (n+1)) x) := by
  rintro ⟨_,_,_,e,h⟩
  cases e
  rw [show wk (iter (n+1)) = iter (n+1) from (iterClosed _).weak _] at h
  cases h.sameEnd (Turns.next (wrapTurn _ _) (.nil _))

theorem oldTest (l : k+k ≤ n) (c) : ForwardTest c k id (entry n) (entry n) := by
  intro i j b a t h
  change k < j at t
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change Forwards (i+1-i) (entry n i) at h
    rw [show i+1-i = 1 by omega,entry,show n-i = n-i-1+1 by omega] at h
    exact (noLiteral _ _ h).elim
  omega

theorem selection (l : k+k ≤ n) : ForwardRun k (row n) id (entry n) :=
  ⟨⟨rowActive l,⟨_,_,rowDemand k n⟩,noMask _ _⟩,oldTest l _⟩

theorem noBound : ¬ ForwardBound (call 0) := by
  rintro ⟨k,_,h⟩
  exact h _ (enters (k+k)) (rowLive _) _ _ (selection (Nat.le_refl _))

theorem exampleClosed : Closed (call 0) ∧ ¬ Tied (call 0) ∧ ¬ ForwardBound (call 0) :=
  ⟨callClosed 0,noTie 0,noBound⟩

/-- The rows can occur on one nested path, with an arbitrarily
    prescribed margin over the preceding complete run length. -/
theorem nested (margin : Nat → Nat) :
    ∃ f : Nat → Tm, f 0 = call 0 ∧ (∀ i, Sol (f i)) ∧
      ∀ i, ∃ n u p s, Complete n (f i) u ∧ Inside u (f (i+1)) ∧
        ForwardRun (n + margin i + 1) (f (i+1)) p s := by
  let D := {t : Tm // t = call 0 ∨ ∃ n, t = row n}
  have reach (t : D) : ∃ n u j, Complete n t.val u ∧ Inside u (row j) := by
    rcases t with ⟨_,rfl|⟨m,rfl⟩⟩
    · exact ⟨1,_,0,⟨.next (opens 0) (.nil _),fun _ h => by cases h⟩,
        (Inside.refl _).under.right⟩
    exact ⟨_,_,m+1,finish m,((tail (.refl _)).next (opens (m+1))).under.right⟩
  have step (i : Nat) (t : D) :
      ∃ a : D, ∃ n u p s, Complete n t.val u ∧ Inside u a.val ∧
        ForwardRun (n + margin i + 1) a.val p s := by
    obtain ⟨n,u,j,h,w⟩ := reach t
    let k := n + margin i + 1
    let m := k+k+j
    exact ⟨⟨_,.inr ⟨m,rfl⟩⟩,n,u,_,_,h,visit w (by unfold m; omega),
      selection (Nat.le_add_right ..)⟩
  let f (i) := Nat.rec (motive := fun _ => D) ⟨_,.inl rfl⟩ (fun j t => (step j t).choose) i
  refine ⟨fun i => (f i).val,rfl,?_,fun i => (step i (f i)).choose_spec⟩
  intro i
  change Sol (f i).val
  rcases (f i).property with h|⟨_,h⟩
  · rw [h]; exact live ..
  rw [h]
  exact rowLive ..

end RangeH.Marks.Clock.PaddedRows
