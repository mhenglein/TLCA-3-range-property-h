import extension.GrowingCalls

/- The two variants realize the two alternatives separately.
   All selected operators in one row are the same in H. -/
namespace RangeH.Marks.Clock.Iteration
open Tm Frontier Guard RangeH.Marks.Thunk

variable {x y t : Tm} {k n i m : Nat} {b : Bool}

theorem used (t) : Uses (pad (some true) t) ∧ ¬ Inner (pad (some true) t) := by
  constructor
  · refine ⟨_,_,_,_,rfl,.nil _,?_⟩
    intro u e
    cases u with
    | v | lam => cases e
    | ap _ a =>
      have h : v 0 = wk a := (Tm.ap.inj e).2
      cases a <;> cases h
  rintro ⟨_,_,_,e,h⟩
  cases e
  cases h

theorem insideOp (t) : Inner (pad (some false) t) ∧ ¬ Uses (pad (some false) t) := by
  constructor
  · exact ⟨_,_,_,rfl,wrapTurn _ _⟩
  rintro ⟨_,_,_,_,h,w,r⟩
  cases h
  cases w with
  | next h e =>
    cases (wrapTurn ident (delay t)).unique h
    cases e with
    | nil => exact r t rfl
    | next z => cases z

theorem notId (h : Closed x) (b) : ¬ IdentityCall (pad (some b) x) := by
  rintro ⟨_,_,e,d⟩
  cases e
  obtain ⟨_,l,p⟩ := Guard.splitLam (identityIff.mp ((opRed b _).eqH.symm.trans d))
  cases l
  have e := p.bdd (show Closed (wk x) from h.mapRen (fun _ j => by omega))
  exact Nat.lt_irrefl _ e

theorem sameOp (b) (h : H x y) : H (op b x) (op b y) :=
  (opRed b x).eqH.trans ((H.abs (h.mapRen Nat.succ)).trans (opRed b y).eqH.symm)

def entry (b n i) :=
  pad (some b) (ap (iter (some b) (n-(i+1))) (call (some b) (n+1)))

def pos (b : Bool) (i : Nat) := 1+i*width b

theorem atEntry (b) (l : i < n) :
    Turns (pos b i) (row (some b) n) (entry b n i) := by
  have h := peel (Nat.le_of_lt l) b (call (some b) (n+1))
  rw [show n-i=n-(i+1)+1 by omega] at h
  exact thenTurns h (.next (increment ..) (.nil _))

theorem entries (b n i j) : Parts (entry b n i) (entry b n j) := by
  have h := (done b (n-(i+1)) (call (some b) (n+1))).red.eqH
  have k := (done b (n-(j+1)) (call (some b) (n+1))).red.eqH
  exact Parts.apps.mpr ⟨.eq (sameOp b (h.trans k.symm)),.eq (.refl _)⟩

theorem rowActive (b) (l : k+k < n) :
    ActiveRun k (row (some b) n) (pos b) (entry b n) := by
  refine ⟨⟨⟨⟨true,?_⟩,?_,fun _ _ _ _ => entries ..⟩,?_⟩,?_⟩
  · intro i j e _
    change pos b i < pos b j
    cases b <;> simp only [pos,width,if_false,if_true,Bool.false_eq_true] <;> omega
  · intro i e
    refine ⟨atEntry _ (by omega),?_⟩
    have first {x y k} (h : Turns k x y) (d : 0 < k) : ∃ z, Turn x z := by
      cases h with
      | nil => omega
      | next f => exact ⟨_,f⟩
    exact first (expose b _) (by cases b <;> decide)
  · intro i _
    exact notId (x := ap (iter (some b) (n-(i+1))) (call (some b) (n+1)))
      ⟨iterClosed ..,callClosed ..⟩ _
  cases b with
  | true => exact .inl (used _).1
  | false => exact .inr fun _ _ => (insideOp _).1

theorem noBound (b) : ¬ ActiveBound (call (some b) 0) := by
  rintro ⟨k,_,h⟩
  exact h _ (enters b (k+k+1)) (rowLive ..) _ _ (rowActive _ (Nat.lt_succ_self _))

/-- Even a single nested path with any prescribed margins does
    not suffice to establish a tie. -/
theorem nested (b) (margin : Nat → Nat) :
    ∃ f : Nat → Tm, f 0 = call (some b) 0 ∧ (∀ i, Sol (f i)) ∧
      ∀ i, ∃ n u p s, Complete n (f i) u ∧ Inside u (f (i+1)) ∧
        ActiveRun (n + margin i + 1) (f (i+1)) p s := by
  let D := {t : Tm // t = call (some b) 0 ∨ ∃ n, t = row (some b) n}
  have reach (t : D) : ∃ n j, Complete n t.val (out (some b) j) := by
    rcases t with ⟨_,rfl|⟨m,rfl⟩⟩
    · exact ⟨1,0,.next (opens ..) (.nil _),fun _ h => by cases h⟩
    exact ⟨_,_,finish ..⟩
  have step (i : Nat) (t : D) :
      ∃ a : D, ∃ n u p s, Complete n t.val u ∧ Inside u a.val ∧
        ActiveRun (n + margin i + 1) a.val p s := by
    obtain ⟨n,j,w⟩ := reach t
    let k := n + margin i + 1
    let m := k+k+1+j
    have v : Inside (out (some b) j) (row (some b) m) :=
      visit (n := j) (Inside.refl _).under.right (by unfold m; omega)
    exact ⟨⟨_,.inr ⟨m,rfl⟩⟩,_,_,_,_,w,v,rowActive b (by change k+k < m; unfold m; omega)⟩
  let f (i) := Nat.rec (motive := fun _ => D) ⟨_,.inl rfl⟩ (fun j t => (step j t).choose) i
  refine ⟨fun i => (f i).val,rfl,?_,fun i => (step i (f i)).choose_spec⟩
  intro i
  change Sol (f i).val
  rcases (f i).property with h|⟨_,h⟩
  · rw [h]; exact live ..
  rw [h]
  exact rowLive ..

end RangeH.Marks.Clock.Iteration
