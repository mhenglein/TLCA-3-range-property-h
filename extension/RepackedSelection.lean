import extension.RepackedMasks
import extension.RepackedNormal

/- A fresh variable and its eta expansion have different beta
   normal forms. At the actual input both expose the same lambda. -/
namespace RangeH.Marks.Clock.RepackedRows
open Tm Frontier

variable {n i j k : Nat}

theorem entries (n i j) : Parts (entry n i) (entry n j) :=
  Parts.apps.mpr ⟨.eq ((iterRed _).eqH.trans (iterRed _).eqH.symm),
    .eq ((trailH _ i).trans (trailH _ j).symm)⟩

theorem used (n i) : Uses (entry n i) := by
  have w := required n i
  have form (j) : ∃ b, iter j = lam b := by cases j <;> exact ⟨_,rfl⟩
  obtain ⟨b,d⟩ := form (n-i)
  refine ⟨_,_,_,_,rfl,by rw [d]; exact .nil _,?_⟩
  rintro u rfl
  obtain ⟨_,_,e,_,k⟩ := w
  cases e
  exact k (ignore (by rw [d]; exact .refl _))

theorem proper (l : k ≤ n) : ProperRun k (row n) id (entry n) := by
  refine ⟨⟨⟨true,fun _ _ e _ => e⟩,?_,fun _ _ _ _ => entries ..⟩,?_⟩
  · intro i h
    refine ⟨peel (Nat.le_trans h l) _,?_⟩
    unfold entry
    cases n-i with
    | zero => exact ⟨_,.beta _ _⟩
    | succ j => exact ⟨_,wrapTurn _ _⟩
  · rintro i _ ⟨_,_,e,h⟩
    cases e
    exact notId _ h

theorem noSend (i j n : Nat) (lt : i < j) (le : j ≤ n) :
    ¬ Sends (j-i) (entry n i) := by
  rintro ⟨_,_,_,_,eq,h,r⟩
  cases eq
  rw [show wk (iter (n-i)) = iter (n-i) from (iterClosed _).weak _] at h
  cases h.sameEnd (peel (n := n-i) (by omega) _)
  rw [show j-i = j-i-1+1 by omega,trail,pack] at r
  obtain ⟨_,e,_⟩ := Guard.splitLam r
  cases e

theorem test (l : k ≤ n) (c) : PureTest c k 0 id (entry n) (entry n) := by
  intro i j b a t
  change 0 < j at t
  have no := noSend 0 j n t (by omega)
  constructor
  · exact fun f => (no f).elim
  rintro (⟨_,h⟩|⟨_,h⟩) <;> exact (no h.sends).elim

theorem selection (l : k ≤ n) : PureRun k 0 (row n) id (entry n) := by
  refine ⟨⟨.inl rfl,fun _ _ a => Nat.pos_of_ne_zero a⟩,proper l,.inl (used ..),
    ⟨0,entry n,?_,fun _ _ => entries ..⟩,noMask _ _,test l _⟩
  intro i _
  rw [Nat.zero_add]
  exact ⟨.here ..,required ..⟩

theorem noBound : ¬ PureBound (call 0) := by
  rintro ⟨k,_,h⟩
  exact h _ (enters k) (rowLive _) _ _ _ (selection (Nat.le_refl _))

/-- The rows can occur on one nested path, with an arbitrarily
    prescribed margin over the preceding complete run length. -/
theorem nested (margin : Nat → Nat) :
    ∃ f : Nat → Tm, f 0 = call 0 ∧ (∀ i, Sol (f i)) ∧
      ∀ i, ∃ n u p s, Complete n (f i) u ∧ Inside u (f (i+1)) ∧
        PureRun (n + margin i + 1) 0 (f (i+1)) p s := by
  let D := {t : Tm // t = call 0 ∨ ∃ n, t = row n}
  have reach (t : D) : ∃ n u j, Complete n t.val u ∧ Inside u (row j) := by
    rcases t with ⟨_,rfl|⟨m,rfl⟩⟩
    · exact ⟨1,_,0,⟨.next (opens 0) (.nil _),fun _ h => by cases h⟩,
        (Inside.refl _).under.right⟩
    exact ⟨_,_,m+1,finish m,((tail (.refl _)).next (opens (m+1))).under.right⟩
  have step (i : Nat) (t : D) :
      ∃ a : D, ∃ n u p s, Complete n t.val u ∧ Inside u a.val ∧
        PureRun (n + margin i + 1) 0 a.val p s := by
    obtain ⟨n,u,j,h,w⟩ := reach t
    let k := n + margin i + 1
    let m := k+j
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

end RangeH.Marks.Clock.RepackedRows
