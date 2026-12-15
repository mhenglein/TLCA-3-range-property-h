import extension.TwoEventDemand
import extension.TwoEventSwitch
import extension.NormalTest

/- An open reduction of F u can be used as the reduction of F I.
   When both reductions are of this kind, an effective identity must
   face another effective identity across the structural comparison. -/
namespace RangeH.Marks.Clock.TwoEvent
open Tm Frontier

variable {C : Tm → Tm} {f l r x y z t a b : Tm} {k : Nat}

theorem Marked.lower (m : Marked k x y z) : Approx z y := by
  induction m with
  | var => exact .var _
  | spot => exact blank _
  | app _ _ i j => exact .app i j
  | abs _ i => exact .abs i

/-- When erasing all the marks costs something, at least one of
    the marks matters on its own with the other marks retained. -/
theorem Marked.pick (m : Marked k x y z) (s : Slot C) (h : ¬ Sync (C z) (C y)) :
    ∃ G, Slot G ∧ C y = G ident ∧ Approx (C z) (G bot) ∧ ¬ Sync (G bot) (G ident) := by
  induction m generalizing C with
  | var => exact (h (.refl _)).elim
  | spot => exact ⟨_,s,rfl,.refl _ _,h⟩
  | abs _ i => exact i (s.compose (.abs .hole)) h
  | @app k x y z a b c m p i j =>
    by_cases e : Sync (C (ap z b)) (C (ap y b))
    · have d : ¬ Sync (C (ap y c)) (C (ap y b)) := by
        intro q
        exact h ((demandRight s p.lower
          (Directed.below ⟨_,_,.refl _,.refl _,m.lower⟩) q).trans e)
      obtain ⟨_,t,u,v,w⟩ := j (s.compose (.right y .hole)) d
      exact ⟨_,t,u,approxTrans (s.approx (.app m.lower (.refl _ _))) v,w⟩
    obtain ⟨_,t,u,v,w⟩ := i (s.compose (.left .hole b)) e
    exact ⟨_,t,u,approxTrans (s.approx (.app (.refl _ _) p.lower)) v,w⟩

private theorem jointOf (h : Approx x y) : Joint y x x := by
  induction h with
  | erase e _ => exact .right e
  | var => exact .var _
  | abs _ i => exact .abs i
  | app _ _ i j => exact .app i j

/-- A normal subterm survives literally in every enlargement at
    the same address unless the address is already dispensable. -/
private theorem face (s : Slot C) (n : OneRedex.Normal t) (e : Approx (C t) y) :
    Sync (C bot) (C t) ∨ ∃ D, Slot D ∧ y = D t ∧ Common (D bot) (C t) (C bot) := by
  induction s generalizing y with
  | hole =>
    change Approx t y at e
    cases NormalTest.full n e
    exact .inr ⟨id,.hole,rfl,.refl _ _,blank _,.left not_sol_bot⟩
  | abs s i =>
    cases e with
    | erase dead _ =>
      have d := (s.approx (blank t)).abs
      exact .inl ⟨0,.erase (fun v => dead (d.sol v)) (fun _ => dead)⟩
    | abs e =>
      rcases i e with h|⟨_,s',rfl,a,b,c⟩
      · exact .inl (h.abs (s.approx (blank _)))
      exact .inr ⟨_,.abs s',rfl,.abs a,.abs b,.abs c⟩
  | left s u i =>
    cases e with
    | erase dead _ =>
      have d := Shape.app (s.approx (blank t)) (.refl _ u)
      exact .inl ⟨0,.erase (fun v => dead (d.sol v)) (fun _ => dead)⟩
    | app e h =>
      rcases i e with q|⟨_,s',rfl,a,b,c⟩
      · exact .inl (q.app (s.approx (blank _)) (.refl _) (.refl _ _))
      exact .inr ⟨_,.left s' _,rfl,.app a h,.app b (.refl _ _),.app c (jointOf h)⟩
  | right u s i =>
    cases e with
    | erase dead _ =>
      have d := Shape.app (.refl _ u) (s.approx (blank t))
      exact .inl ⟨0,.erase (fun v => dead (d.sol v)) (fun _ => dead)⟩
    | app h e =>
      rcases i e with q|⟨_,s',rfl,a,b,c⟩
      · exact .inl ((Sync.refl _).app (.refl _ _) q (s.approx (blank _)))
      exact .inr ⟨_,.right _ s',rfl,.app h a,.app (.refl _ _) b,.app (jointOf h) c⟩

theorem normalTransfer (s : Slot C) (n : OneRedex.Normal t) (e : Approx (C t) y)
    (bad : ¬ Sync (C bot) (C t)) :
    ∃ D, Slot D ∧ y = D t ∧ Approx (C bot) (D bot) ∧ ¬ Sync (D bot) (D t) := by
  obtain ⟨_,p,rfl,q⟩ := (face s n e).resolve_left bad
  exact ⟨_,p,rfl,q.1,fun h => bad (q.sync e h)⟩

private theorem allFree (t : Tm) :
    Marked 0 (inst t (v 0)) (inst t ident) (inst t bot) := by
  apply (Marked.same 0 t).subst (s := push (v 0) v) rfl
  intro i
  cases i with
  | zero => exact .spot _
  | succ => exact .var _ _

private theorem supply (c : Closed f) (p : Red (ap f (v 0)) l) (t) :
    Red (ap f t) (inst l t) := by
  have g := p.mapSub (s := push t v) (r := push t v) (fun _ => .refl _)
  rw [sub,c.fixed] at g
  exact g

/-- If the reduction on the left can be made with the input still
    open, a failure requires one literal I on each side. On the
    right the new obstruction persists after supplying Ω. -/
theorem transfer (c : Closed f) (p : Red (ap f (v 0)) l) (q : Red (ap f (v 0)) r)
    (h : Approx (inst l ident) r) (bad : ¬ H (ap f ident) (ap f bot)) :
    ∃ C D, Slot C ∧ Slot D ∧ inst l ident = C ident ∧ inst r bot = D ident ∧
      Approx (inst l bot) (C bot) ∧ Approx (C bot) (D bot) ∧
      Below (D ident) (D bot) ∧ ¬ Sync (C bot) (C ident) ∧ ¬ Sync (D bot) (D ident) := by
  have a := supply c p ident
  have b := supply c p bot
  have d := supply c q bot
  have z : ¬ Sync (inst l bot) (inst l ident) :=
    fun e => bad (a.eqH.trans (e.eqH.symm.trans b.eqH.symm))
  obtain ⟨C,g,e,w,v⟩ := (allFree l).pick .hole z
  change inst l ident = C ident at e
  have t : Approx (C ident) (inst r bot) := by
    have t := h.mapSub (s := push bot Tm.v) (r := push bot Tm.v) (fun _ => .refl _ _)
    rw [Closed.fixed (a.bdd (show Closed (ap f ident) from ⟨c,ci⟩)),e] at t
    exact t
  obtain ⟨D,j,k,n,m⟩ := normalTransfer g (.abs (.var _)) t v
  have below : Below (inst l bot) (D bot) :=
    Directed.below ⟨_,_,.refl _,.refl _,approxTrans w n⟩
  exact ⟨_,_,g,j,e,k,w,n,(Below.eq (k ▸ d.eqH.symm.trans b.eqH)).trans below,v,m⟩

theorem transferTest (c : Closed f) (p : Red (ap f (v 0)) l) (q : Red (ap f (v 0)) r)
    (h : Approx (inst l ident) r)
    (test : ∀ D, Slot D → inst r bot = D ident → Below (D ident) (D bot) →
      Sync (D bot) (D ident)) : H (ap f ident) (ap f bot) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,_,_,s,_,e,_,_,b,_,w⟩ := transfer c p q h bad
  exact w (test _ s e b)

end RangeH.Marks.Clock.TwoEvent
