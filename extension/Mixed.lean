import extension.Boundary

/- Any first loss of protection can be witnessed in a fixed context,
   changing just the two copies of a single argument. -/
namespace RangeH.Marks
open Tm Guard Code Frontier

variable {f : Tm → Tm} {a b t x y : Tm}

theorem Protected.abs (p : Protected a) : Protected (lam a) := by
  intro t e r
  cases e with
  | abs e => exact .abs (p e (bodyBelow r))
  | erase u _ => exact .uns (fun s => u (belowSol r s)) u

/-- Erasures either bypass the hole or give a smaller context with
    a pruning in the hole. The same smaller context works for any input. -/
private theorem peel (h : Slot f) (d : Approx t (f a)) :
    (∀ b, Approx t (f b)) ∨
      ∃ g x, Slot g ∧ (∀ b, Approx (g b) (f b)) ∧ Approx x a ∧ t = g x := by
  induction h generalizing t with
  | hole => exact .inr ⟨id,t,.hole,fun _ => .refl _ _,d,rfl⟩
  | abs _ ih =>
    cases d with
    | erase u _ => exact .inl (fun _ => .erase u (by simp))
    | abs e =>
      rcases ih e with all|⟨g,x,k,m,n,rfl⟩
      · exact .inl (fun b => .abs (all b))
      exact .inr ⟨_,_,.abs k,fun b => .abs (m b),n,rfl⟩
  | left _ _ ih =>
    cases d with
    | erase u _ => exact .inl (fun _ => .erase u (by simp))
    | app e j =>
      rcases ih e with all|⟨g,x,k,m,n,rfl⟩
      · exact .inl (fun b => .app (all b) j)
      exact .inr ⟨_,_,.left k _,fun b => .app (m b) j,n,rfl⟩
  | right _ _ ih =>
    cases d with
    | erase u _ => exact .inl (fun _ => .erase u (by simp))
    | app j e =>
      rcases ih e with all|⟨g,x,k,m,n,rfl⟩
      · exact .inl (fun b => .app j (all b))
      exact .inr ⟨_,_,.right _ k,fun b => .app j (m b),n,rfl⟩

private theorem parts (e : Approx t (box a a)) (s : Sol t) :
    ∃ x y, Approx x a ∧ Approx y a ∧ Twin t (box x y) := by
  unfold box at e
  cases e with
  | erase u _ => exact (u s).elim
  | abs e =>
    cases s with | under s =>
    cases e with
    | erase u _ => exact (u s).elim
    | app e r =>
      cases e with
      | erase u _ => exact (u (Sol.left s)).elim
      | app h l =>
        cases h with
        | erase u _ => exact (u (Sol.left (Sol.left s))).elim
        | var =>
          obtain ⟨i,j⟩ := undoRen (s := Nat.pred) (fun _ => rfl) l
          obtain ⟨k,m⟩ := undoRen (s := Nat.pred) (fun _ => rfl) r
          exact ⟨_,_,i,k,.abs (.app (.app (.var _) j) m)⟩

private theorem oneCopy (e : Approx x a) (d : Approx y a)
    (k : (¬ Sol x) ∨ (¬ Sol y) ∨ H x y) :
    ∃ u, Approx u (duplicate a) ∧ H u (box x y) := by
  have blank : Approx bot (v 0) := .erase not_sol_bot (by simp)
  rcases k with l|r|h
  · refine ⟨ap (lam (box bot (v 0))) y,.app (.abs (boxApprox blank (.var _))) d,
      (H.beta _ _).trans ?_⟩
    rw [inst,boxSub,co.fixed]
    exact .abs (.app (.app (.refl _) ((H.toBot l).symm.mapRen Nat.succ)) (.refl _))
  · refine ⟨ap (lam (box (v 0) bot)) x,.app (.abs (boxApprox (.var _) blank)) e,
      (H.beta _ _).trans ?_⟩
    rw [inst,boxSub,co.fixed]
    exact .abs (.app (.refl _) ((H.toBot r).symm.mapRen Nat.succ))
  exact ⟨duplicate x,.app (.refl _ _) e,(duplicateRed _).eqH.trans
      (.abs (.app (.refl _) (h.mapRen Nat.succ)))⟩

/-- Both whole terms are closed. The subterms in the hole can use
    indices bound by the context. -/
def MixedRule := ∀ ⦃f⦄, Slot f → ∀ a x y, Closed (f (duplicate a)) → Closed (f (box x y)) →
  Protected (f (duplicate a)) → Approx x a → Approx y a → Sol x → Sol y → (¬ H x y) →
  Below (f (box a a)) (f (box x y)) → H (f (box a a)) (f (box x y))

/-- The two prunings use the entire shared argument between them.
    Any further proper pruning retaining the comparison returns to
    the H-class of the original term. -/
def BoundaryRule := ∀ ⦃f⦄, Slot f → ∀ a x y, Closed (f (duplicate a)) → Closed (f (box x y)) →
  Protected (f (duplicate a)) → Merge x y a → Sol x → Sol y → (¬ H x y) →
  Boundary (f (box a a)) (f (box x y)) →
  Below (f (box a a)) (f (box x y)) → H (f (box a a)) (f (box x y))

private theorem BoundaryRule.openTerms (r : BoundaryRule) (k : Slot f) (p : Protected (f (duplicate a)))
    (e : Merge x y a) (l : Sol x) (s : Sol y) (ne : ¬ H x y)
    (d : Boundary (f (box a a)) (f (box x y))) (b : Below (f (box a a)) (f (box x y))) : H (f (box a a)) (f (box x y)) := by
  have aux (n) (f) (k : Slot f) (p : Protected (f (duplicate a)))
      (d : Boundary (f (box a a)) (f (box x y))) (b : Below (f (box a a)) (f (box x y)))
      (u : Bdd n (f (duplicate a))) (v : Bdd n (f (box x y))) :
      H (f (box a a)) (f (box x y)) := by
    induction n generalizing f with
    | zero => exact r k a x y u v p e l s ne d b
    | succ n ih => exact unabsH (ih _ (.abs k) p.abs d.abs (.abs b) u v)
  obtain ⟨n,u⟩ := bounded (f (duplicate a))
  obtain ⟨m,v⟩ := bounded (f (box x y))
  exact aux (max n m) f k p d b (u _ (by omega)) (v _ (by omega))

private theorem BoundaryRule.test (r : BoundaryRule) (h : Slot f)
    (p : Protected (f (duplicate a))) (d : Approx t (f (box a a)))
    (b : Below (f (box a a)) t) (witness : Boundary (f (box a a)) t) :
    H (f (box a a)) t := by
  have q := h.eqH (duplicateRed a).eqH
  have rev := (Below.eq q).trans b
  rcases peel h d with all|⟨g,w,k,m,n,rfl⟩
  · exact q.symm.trans (p (all _) rev)
  by_cases s : Sol w
  case neg =>
    have u : Approx w (duplicate a) := .erase s (by simp)
    exact q.symm.trans (p (approxTrans (k.approx u) (m _)) rev)
  obtain ⟨x,y,e,i,j⟩ := parts n s
  have z := (k.twin j).eqH
  have lifted (v : (¬ Sol x) ∨ (¬ Sol y) ∨ H x y) : H (f (box a a)) (g w) := by
    obtain ⟨u,l,t⟩ := oneCopy e i v
    have eq := z.trans (k.eqH t).symm
    exact q.symm.trans ((p (approxTrans (k.approx l) (m _))
      (rev.trans (.eq eq))).trans eq.symm)
  by_cases l : Sol x
  case neg => exact lifted (.inl l)
  by_cases u : Sol y
  case neg => exact lifted (.inr (.inl u))
  by_cases v : H x y
  · exact lifted (.inr (.inr v))
  obtain ⟨j₀,mr⟩ := mergeExists e i
  have le : Approx (g (duplicate j₀)) (f (duplicate a)) :=
    approxTrans (k.approx (.app (.refl _ _) (mr.2.2 e i))) (m _)
  have c := k.eqH (duplicateRed j₀).eqH
  have wle := Directed.below ⟨_,_,.refl _,.refl _,k.approx (boxApprox mr.1 mr.2.1)⟩
  have same := p le (rev.trans ((Below.eq z).trans (wle.trans (.eq c.symm))))
  have top := (q.symm.trans same).trans c
  have pg : Protected (g (duplicate j₀)) := p.pull (.fill ⟨le,same.symm⟩)
  have bd := witness.congr top (k.twin j)
  exact top.trans ((r.openTerms k pg mr l u v bd ((Below.congr top z).mp b)).trans z.symm)

theorem boundaryCriterion : AntisymmetricH ↔ BoundaryRule := by
  constructor
  · intro h _ k _ _ _ _ _ _ e _ _ _ _ b
    exact h _ _ b (Directed.below ⟨_,_,.refl _,.refl _,k.approx (boxApprox e.1 e.2.1)⟩)
  intro r
  apply protectionCriterion.mpr
  intro f h a _ p t d b
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,e,k,l,m⟩ := minimalFailure b ne
  exact l (r.test h p (approxTrans e d) k m)

/-- If the implication ever fails, choose the same context on both
    sides. The two copies differ in H and neither can be unsolvable. -/
theorem mixedCriterion : AntisymmetricH ↔ MixedRule := by
  constructor
  · intro h _ k _ _ _ _ _ _ e i _ _ _ b
    exact h _ _ b (Directed.below ⟨_,_,.refl _,.refl _,k.approx (boxApprox e i)⟩)
  intro h
  apply boundaryCriterion.mpr
  intro _ k a x y u v p m l s ne _ b
  exact h k a x y u v p m.1 m.2.1 l s ne b

end RangeH.Marks
