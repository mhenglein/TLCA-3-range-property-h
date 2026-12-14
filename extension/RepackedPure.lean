import extension.RepackedInput

/- With a solvable input, applying each point to I recovers it.
   The same calls can be selected in either comparison order. -/
namespace RangeH.Marks.Clock.RepackedRows
open Tm Frontier

variable {x : Tm} {k l : Nat}

theorem pointEvent (x k i) : ∃ u, Turn (point k x i) u := by
  unfold point
  cases k-i with
  | zero => exact ⟨_,.beta _ _⟩
  | succ => exact ⟨_,wrapTurn _ _⟩

private theorem dropToInput (x i) : Red (trail i (boxIn x)) (boxIn x) := by
  induction i with
  | zero => exact .refl _
  | succ i h => exact (trailDrop x i).trans h

private theorem pointParts (x k i j) : Parts (point k x i) (point k x j) :=
  Parts.apps.mpr ⟨.eq ((iterRed _).eqH.trans (iterRed _).eqH.symm),
    .eq ((dropToInput x i).eqH.trans (dropToInput x j).eqH.symm)⟩

private theorem pointRequired (h : Sol x) (k i) : Required (point k x i) := by
  refine ⟨_,_,rfl,notId _,?_⟩
  intro e
  have a : Red (ap base bot) (lam (ap (v 0) (ap bot first))) := .beta _ _
  have b : Red (ap (lam (ap (v 0) (ap bot first))) ident) (ap ident (ap bot first)) :=
    .beta _ _
  have dead : Red (ap (ap (iter (k-i)) bot) ident) (ap bot first) :=
    ((iterRed _).apL.trans a).apL.trans (b.trans (.beta _ _))
  have live : Red (ap (point k x i) ident) x :=
    (dropToInput x i).apR.apL.trans (decode (k-i) x)
  have eq := dead.eqH.symm.trans ((e.eqH.app (.refl ident)).trans live.eqH)
  exact not_sol_bot (eq.symm.sol h).left

private theorem pointUses (x k i) : Uses (point k x i) := by
  obtain ⟨_,_,_,_,eq,r,b⟩ := used k i
  cases eq
  exact ⟨_,_,_,_,rfl,r,b⟩

private theorem arranged (h : Sol x) {p : Nat → Nat} (ear : Earliest k l p)
    (bound : ∀ i, i ≤ k → p i ≤ k)
    (order : ∃ side, ∀ i j, i < j → j ≤ k → Events.Along side (p i) (p j)) :
    PureRun k l (inputRow k x) p (fun i => point k x (p i)) := by
  refine ⟨ear,⟨⟨order,fun i a => ⟨peel (bound i a) _,pointEvent ..⟩,
    fun _ _ _ _ => pointParts ..⟩,?_⟩,.inl (pointUses ..),
    ⟨0,fun i => point k x (p (l+i)),fun _ _ => ⟨.here ..,pointRequired h ..⟩,
      fun _ _ => pointParts ..⟩,noMask _ _,?_⟩
  · rintro i _ ⟨_,_,e,d⟩
    cases e
    exact notId _ d
  intro i j lt side later
  have no : ¬ Sends (p j-p l) (point k x (p l)) := by
    rintro ⟨_,_,_,_,eq,path,r⟩
    cases eq
    exact noSend _ _ k later (bound j (by omega)) ⟨_,_,_,_,rfl,path,r⟩
  constructor
  · exact fun w => (no w).elim
  rintro (⟨_,w⟩|⟨_,w⟩) <;> exact (no w.sends).elim

theorem inputPure (h : Sol x) (k) : PureRun k 0 (inputRow k x) id (point k x) :=
  arranged h ⟨.inl rfl,fun _ _ d => Nat.pos_of_ne_zero d⟩ (fun _ a => a)
    ⟨true,fun _ _ e _ => e⟩

theorem inputReverse (h : Sol x) (k) :
    PureRun k k (inputRow k x) (fun i => k-i) (fun i => point k x (k-i)) :=
  arranged h ⟨.inr rfl,fun i _ _ => by change k-k < k-i; omega⟩ (fun _ _ => Nat.sub_le ..)
    ⟨false,fun _ _ _ _ => by change _ < _; omega⟩

end RangeH.Marks.Clock.RepackedRows
