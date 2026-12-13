import extension.MarkFamily

/- Any finite partial order with a least element can be realized,
   including ones with no meets or joins. No lattice data are required. -/
namespace RangeH.Marks
open Tm Guard Code Frontier

structure Pointed (α : Type) where
  all : List α
  full : ∀ a, a ∈ all
  le : α → α → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  anti : ∀ {a b}, le a b → le b a → a = b
  zero : α
  least : ∀ a, le zero a

variable {α : Type}

structure Presents (r : Pointed α) (f : Tm) (v : α → Tm) : Prop where
  closed : Closed f
  values : ∀ a, Closed (v a)
  covers : ∀ x, Closed x → ∃ a, H (ap f x) (v a)
  hits : ∀ a, ∃ x, Closed x ∧ H (ap f x) (v a)
  order : ∀ a b, Below (v a) (v b) ↔ r.le a b

variable {r : Pointed α} {f : Tm} {v : α → Tm}

theorem Presents.equal (p : Presents r f v) (a b) : H (v a) (v b) ↔ a = b := by
  constructor
  · intro h
    exact r.anti ((p.order _ _).mp (.eq h)) ((p.order _ _).mp (.eq h.symm))
  · rintro rfl; exact .refl _

theorem Presents.exact {n : Nat} {t : Pointed (Fin n)} {w : Fin n → Tm}
    (p : Presents t f w) : ExactRange f n :=
  ⟨p.closed,w,p.hits,fun i j ne h => ne ((p.equal i j).mp h),p.covers⟩

theorem bitOrder (a b : Prop) : Below (bit a) (bit b) ↔ (a → b) := by
  by_cases x : a
  · rw [on x]
    by_cases y : b
    · rw [on y]; exact ⟨fun _ _ => y,fun _ => .refl _⟩
    · rw [off y]
      exact ⟨fun h => (not_sol_bot (belowSol h sol_ident)).elim,fun e => (y (e x)).elim⟩
  · rw [off x]; exact ⟨fun _ h => (x h).elim,fun _ => .least _⟩

namespace Pointed
variable (t : Pointed α)

noncomputable def tag (a : α) := tuple t.all (fun b => bit (t.le b a))

theorem tagClosed (a) : Closed (t.tag a) :=
  tupleClosed (v := fun b => bit (t.le b a)) (fun _ => bitClosed _) _

theorem tagOrder (a b) : Below (t.tag a) (t.tag b) ↔ t.le a b := by
  constructor
  · intro h
    exact (bitOrder _ _).mp (tupleReflect (u := fun i => bit (t.le i a))
      (v := fun i => bit (t.le i b)) h (t.full a)) (t.refl a)
  · intro h
    exact tupleBelow (u := fun i => bit (t.le i a)) (v := fun i => bit (t.le i b))
      (fun i => (bitOrder _ _).mpr (fun g => t.trans g h)) _

open Classical in
noncomputable def val (p : Route) (a : α) :=
  ap p.xi (if a = t.zero then bot else token (t.tag a))

theorem zeroVal (p) : t.val p t.zero = ap p.xi bot := by simp only [val,if_true]

theorem otherVal (p) {a} (h : a ≠ t.zero) :
    t.val p a = ap p.xi (token (t.tag a)) := by simp only [val,if_neg h]

theorem valClosed (p : Route) (a) : Closed (t.val p a) := by
  by_cases h : a = t.zero
  · rw [h,t.zeroVal]; exact ⟨p.closedXi,co⟩
  · rw [t.otherVal p h]; exact ⟨p.closedXi,tokenClosed (t.tagClosed _)⟩

theorem valOrder (p : Route) (a b) : Below (t.val p a) (t.val p b) ↔ t.le a b := by
  by_cases h : a = t.zero
  · rw [h,t.zeroVal]
    exact ⟨fun _ => t.least _,fun _ => .app (.refl _) (.least _)⟩
  rw [t.otherVal p h]
  by_cases e : b = t.zero
  · rw [e,t.zeroVal]
    exact ⟨fun k => (aboveBottom p (t.tagClosed _) k).elim,fun l => (h (t.anti l (t.least _))).elim⟩
  rw [t.otherVal p e]
  exact (imageOrder p (t.tagClosed _) (t.tagClosed _)).trans (t.tagOrder _ _)

/-- A tuple indexed by the whole list. In the zero slot repeat any
    nonzero tag. The new least value is already supplied by Ω. -/
theorem nonsingleton {b} (hb : b ≠ t.zero) : ∃ f w, Presents t f w := by
  classical
  let nz (a : α) := if a = t.zero then b else a
  have nonzero (a) : nz a ≠ t.zero := by
    unfold nz; split
    · exact hb
    · assumption
  obtain ⟨p,f,h⟩ := family t.all t.full b (t := fun i => t.tag (nz i)) (fun _ => t.tagClosed _)
  refine ⟨f,t.val p,h.closed,t.valClosed p,?_,?_,t.valOrder p⟩
  · intro x cx
    rcases h.cover x cx with a|⟨i,a⟩
    · exact ⟨t.zero,by rw [t.zeroVal]; exact a⟩
    · exact ⟨nz i,by rw [t.otherVal p (nonzero i)]; exact a⟩
  · intro a
    by_cases ha : a = t.zero
    · rw [ha,t.zeroVal]; exact ⟨bot,co,h.bottom⟩
    rw [t.otherVal p ha]
    have eq : nz a = a := if_neg ha
    simpa only [eq] using h.hit a

end Pointed

/-- Every finite partial order with a least element occurs as the
    entire image on closed inputs, with equality in H. -/
theorem finiteOrders (t : Pointed α) : ∃ f v, Presents t f v := by
  by_cases h : ∃ b, b ≠ t.zero
  · obtain ⟨b,hb⟩ := h; exact t.nonsingleton hb
  have e (a : α) : a = t.zero := Classical.byContradiction fun n => h ⟨a,n⟩
  refine ⟨bot,fun _ => bot,co,fun _ => co,fun x _ => ⟨t.zero,H.botApp x⟩,
    fun _ => ⟨bot,co,H.botApp _⟩,?_⟩
  intro a b
  rw [e a]
  exact ⟨fun _ => t.least _,fun _ => .refl _⟩

/-- A characterization among finite partial orders. This does not assume
    that the ambient preorder is antisymmetric on all H-classes. -/
theorem orderSpectrum (all : List α) (full : ∀ a, a ∈ all) (le : α → α → Prop)
    (refl : ∀ a, le a a) (trans : ∀ {a b c}, le a b → le b c → le a c)
    (anti : ∀ {a b}, le a b → le b a → a = b) :
    (∃ f, Closed f ∧ ∃ w : α → Tm, (∀ a, Closed (w a)) ∧
      (∀ x, Closed x → ∃ a, H (ap f x) (w a)) ∧
      (∀ a, ∃ x, Closed x ∧ H (ap f x) (w a)) ∧
      (∀ a b, H (w a) (w b) ↔ a = b) ∧
      (∀ a b, Below (w a) (w b) ↔ le a b)) ↔ ∃ z, ∀ a, le z a := by
  constructor
  · rintro ⟨g,_,w,_,cover,hit,_,ord⟩
    obtain ⟨z,hz⟩ := cover bot co
    refine ⟨z,fun a => ?_⟩
    obtain ⟨x,_,h⟩ := hit a
    exact (ord z a).mp ((Below.congr hz h).mp (.app (.refl g) (.least x)))
  · rintro ⟨z,least⟩
    obtain ⟨g,w,p⟩ := finiteOrders (α := α) ⟨all,full,le,refl,trans,anti,z,least⟩
    exact ⟨g,p.closed,w,p.values,p.covers,p.hits,p.equal,p.order⟩

end RangeH.Marks
