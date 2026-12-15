import extension.TwoEventTally

/- Follow a single serialization with no condition on the
   opposite one. Each lambda name pays for at most one copy,
   remaining or fired, at every cut. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index.Origin
open Tm Frontier

variable {x y : L} {t u b a : Tm} {ps : List Contraction} {P : List Word}

private theorem layer (c : Context) (l : Light b a) (v : Typed x)
    (e : x.raw = c.atTerm (ap (lam b) a)) :
    ∃ p z, Batch [p] x z ∧ z.raw = c.atTerm (inst b a) ∧
      ∀ k, tally k z + delta k (tag p) ≤ tally k x := by
  induction c generalizing x with
  | hole =>
    cases x with
    | v | lam => cases e
    | ap p f d =>
      cases f with
      | v | ap => cases e
      | lam r m =>
        cases e
        exact ⟨_,_,.beta (List.mem_cons_self ..) (.refl ..) (.refl ..),rawFire ..,
          fun k => fireBound k p r m d v.2.1.2 v.2.2 l⟩
  | abs c i =>
    cases x with
    | v | ap => cases e
    | lam p m =>
      change lam m.raw = lam _ at e
      obtain ⟨_,_,q,r,h⟩ := i v.2 (Tm.lam.inj e)
      exact ⟨_,_,.abs q,congrArg lam r,fun k => by
        rw [tallyLam,tallyLam,Nat.add_assoc]; exact Nat.add_le_add_left (h _) _⟩
  | left c d i =>
    cases x with
    | v | lam => cases e
    | ap p f g =>
      change ap f.raw g.raw = ap _ _ at e
      obtain ⟨w,rfl⟩ := Tm.ap.inj e
      obtain ⟨_,_,q,r,h⟩ := i v.2.1 w
      exact ⟨_,_,.app q (.refl _ g),congrArg (fun z => ap z g.raw) r,fun k => by
        rw [tallyApp,tallyApp]; have := h k; omega⟩
  | right d c i =>
    cases x with
    | v | lam => cases e
    | ap p f g =>
      change ap f.raw g.raw = ap _ _ at e
      obtain ⟨rfl,w⟩ := Tm.ap.inj e
      obtain ⟨_,_,q,r,h⟩ := i v.2.2 w
      exact ⟨_,_,.app (.refl _ f) q,congrArg (ap f.raw) r,fun k => by
        rw [tallyApp,tallyApp]; have := h k; omega⟩

def Cheap (ps : List Contraction) := ∀ d ∈ ps, Light d.body d.arg

theorem serial (s : Serial t ps u) (h : Cheap ps) (v : Typed x) (e : x.raw = t) :
    ∃ P z, Trip P x z ∧ z.raw = u ∧
      ∀ k, tally k z + (P.map tag).count k ≤ tally k x := by
  induction s generalizing x with
  | nil => exact ⟨[],_,.refl _,e,fun _ => Nat.le_refl _⟩
  | cons c _ i =>
    obtain ⟨p,z,w,f,j⟩ := layer c.ctx (h c (List.mem_cons_self ..)) v e
    obtain ⟨P,y,r,b,k⟩ := i (fun _ a => h _ (List.mem_cons_of_mem _ a)) (v.red (.step w (.refl _))) f
    refine ⟨p::P,y,.step (w.mono (by simp)) (r.mono (by simp)),b,?_⟩
    intro n
    have a := j n
    have g := k n
    simp only [List.map_cons,List.count_cons,beq_iff_eq,delta] at *
    split <;> split at a <;> omega


private theorem counted (l : List Nat) : l.Nodup ↔ ∀ i, l.count i ≤ 1 := by
  induction l with
  | nil => simp
  | cons a s h =>
    rw [List.nodup_cons,h]
    constructor
    · rintro ⟨d,k⟩ i
      by_cases e : a = i
      · subst i; simp [List.count_eq_zero.mpr d]
      simpa [List.count_cons,e] using k i
    intro k
    have e := k a
    simp at e
    refine ⟨List.count_eq_zero.mp e,fun i => ?_⟩
    have f := k i
    rw [List.count_cons] at f
    omega

def Thin (t u : Tm) := ∃ ps, Serial t ps u ∧ Cheap ps

theorem Thin.independent (h : Thin t u) :
    ∃ P z, Trip P (mark 0 t) z ∧ z.raw = u ∧ Independent P z := by
  obtain ⟨_,s,l⟩ := h
  obtain ⟨P,z,j,r,v⟩ := serial s l (mark.typed 0 t) (mark.raw ..)
  have d (k) : (available z).count k + (P.map tag).count k ≤ 1 := by
    have b := (counted _).mp (start t) k
    have a := v k
    simp only [available,List.count_append,tally] at *
    omega
  refine ⟨_,_,j,r,(counted _).mpr (fun k => by have := d k; omega),?_⟩
  intro p e m
  have : 0 < (P.map tag).count (tag p) := List.count_pos_iff.mpr (List.mem_map.mpr ⟨_,e,rfl⟩)
  have := d (tag p)
  have := List.count_pos_iff.mpr m
  omega

theorem Thin.right (h : Thin t u) (f : Tm) : Thin (ap f t) (ap f u) := by
  obtain ⟨_,p,q⟩ := h
  induction p with
  | nil => exact ⟨[],.nil _,by simp [Cheap]⟩
  | cons c _ i =>
    obtain ⟨_,s,l⟩ := i (fun _ e => q _ (List.mem_cons_of_mem _ e))
    refine ⟨_,.cons ⟨.right f c.ctx,c.body,c.arg⟩ s,?_⟩
    intro d e
    rcases List.mem_cons.mp e with rfl|e
    · exact q c (List.mem_cons_self ..)
    exact l d e

theorem interval {z r : Tm} (p : Red t u) (q : Red t r)
    (i : Approx u z) (j : Approx z r) (d : Thin t u ∨ Thin t r) : H t z := by
  have v := mark.typed 0 t
  apply p.eqH.trans
  rcases d with d|d
  · obtain ⟨_,b,x,e,k⟩ := d.independent
    obtain ⟨_,a,y,g⟩ := Trip.label q (mark 0 t) (mark.raw ..)
    rw [← e] at i ⊢
    rw [← g] at j
    exact one (mark.same ..) y x (approxTrans i j) v v (.inr k) .interval _ i j
  obtain ⟨_,a,y,g,k⟩ := d.independent
  obtain ⟨_,b,x,e⟩ := Trip.label p (mark 0 t) (mark.raw ..)
  rw [← e] at i ⊢
  rw [← g] at j
  exact one (mark.same ..) y x (approxTrans i j) v v (.inl k) .interval _ i j

open FixedOperator

theorem earlier {z l r : Tm} {forward : Bool}
    (h : if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a))
    (p : Red a l) (q : Red b r) (i : Approx l z) (j : Approx z r)
    (d : if forward then Thin a l else Thin b r) : H (ap D a) (ap D z) := by
  have u : Approx (ap D l) (ap D z) := .app (.refl _ _) i
  have v : Approx (ap D z) (ap D r) := .app (.refl _ _) j
  cases forward with
  | true => exact interval p.apR (h.red.trans q.apR) u v (.inl (Thin.right d D))
  | false =>
    exact h.red.eqH.symm.trans (interval (h.red.trans p.apR) q.apR u v (.inr (Thin.right d D)))

end RangeH.Marks.Clock.TwoEvent.History.Index.Origin
