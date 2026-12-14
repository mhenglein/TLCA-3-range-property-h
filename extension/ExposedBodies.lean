import extension.CallDecrease
import extension.GuardedCopies

/- The template in a permitted contraction can duplicate freely.
   In the application case its left child must be unable to become
   a lambda until the bound variable has been supplied. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard
namespace Rule

variable {g h : Rule} {t u f a k b x y z d w : Tm}

def Visible (b a : Tm) :=
  (∃ d, inst b a = lam d) ∨ ∃ f d, b = ap f d ∧ Blocked f

def Exposed (b a : Tm) :=
  ∀ s, Sol (sub s (inst b a)) → Visible (sub (up s) b) (sub s a)

theorem Exposed.subst (e : Exposed b a) (r) : Exposed (sub (up r) b) (sub r a) := by
  intro s h
  rw [← sub_inst,sub_sub] at h
  rw [sub_sub,sub_sub]
  have eq : (fun i => sub (up s) (up r i)) = up (fun i => sub s (r i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact sub_wk _ _
  rw [eq]
  exact e _ h

theorem Visible.step (e : Visible b a) (p : Red b d) (q : Red a t) : Visible d t := by
  rcases e with ⟨_,h⟩|⟨_,_,rfl,k⟩
  · have j : Red (inst b a) (inst d t) := by
      apply p.mapSub
      intro i
      cases i with
      | zero => exact q
      | succ => exact .refl _
    rw [h] at j
    obtain ⟨_,eq,_⟩ := splitLam j
    exact .inl ⟨_,eq⟩
  obtain ⟨_,_,rfl,j,_⟩ := k.split p
  exact .inr ⟨_,_,rfl,k.red j⟩

theorem Exposed.step (e : Exposed b a) (p : Par b d) (q : Par a t) : Exposed d t := by
  intro s h
  have i := p.red.mapSub (s := up s) (fun _ => Red.refl _)
  have j := q.red.mapSub (s := s) (fun _ => Red.refl _)
  have u : Red (inst b a) (inst d t) := by
    apply p.red.mapSub
    intro k
    cases k with
    | zero => exact q.red
    | succ => exact .refl _
  exact (e s (h.back (u.mapSub (fun _ => .refl _)))).step i j

def exposed : Rule := ⟨Exposed,Exposed.step,Exposed.subst⟩

theorem exposedDecreasing : exposed.Decreasing := by
  intro b a e s k d eq n h
  have p : Visible b a := by
    have j : up v = v := by funext i; cases i <;> rfl
    simpa only [j,sub_id] using (show Exposed b a from e) v (by
      rw [sub_id]; exact s.fwd (Red.beta _ _))
  rcases p with ⟨_,l⟩|⟨_,_,rfl,l⟩
  · rw [l] at eq
    cases eq
  rw [← eq] at h
  exact .more (.refl _) l h

theorem Exposed.dead (h : ¬ Sol (inst b a)) : Exposed b a :=
  fun _ s => (h (Sol.pull s)).elim

theorem Exposed.returns (e : inst b a = lam d) : Exposed b a := by
  intro s _
  exact .inl ⟨_,by rw [← sub_inst,e]; rfl⟩

theorem Exposed.abs (b a) : Exposed (lam b) a := .returns rfl

theorem Exposed.identity (a) : Exposed (v 0) (lam a) := .returns rfl

theorem Exposed.openApp (d a) (e : ∀ s, Blocked (sub (up s) f)) : Exposed (ap f d) a :=
  fun s _ => .inr ⟨_,_,rfl,e s⟩

theorem BlockedOfNeutral (e : Red f k) (p : Neutral k) : Blocked f := by
  intro c l
  obtain ⟨_,j,r⟩ := e.join l
  obtain ⟨_,rfl,_⟩ := splitLam r
  have pass {u v} (h : Neutral u) (d : Red u v) : Neutral v := by
    induction d with
    | refl => exact h
    | step q _ i => exact i (h.par q)
  cases pass p j

theorem Exposed.feed (e : HeadChain.First b d) (a) : Exposed b a := by
  have aux {t u} (h : HeadChain.First t u) : Neutral t := by
    induction h with
    | here => exact .app (.var _)
    | more _ i => exact .app i
  cases e with
  | here => exact .openApp _ _ fun _ => BlockedOfNeutral (.refl _) (.var _)
  | more h => exact .openApp _ _ fun s => BlockedOfNeutral (.refl _) (aux (h.subst s))

theorem exposedAgree (l : Approx x y) (p : exposed.Path x t) (q : exposed.Path y u)
    (r : Approx u t) : Sync x y ∧ Sync u t :=
  falling l p q r exposedDecreasing exposedDecreasing

theorem exposedInterval (p : exposed.Path x t) (q : exposed.Path x u)
    (i : Approx u y) (j : Approx y t) : Sync u y ∧ H u y := by
  have e := (exposedAgree (.refl _ _) p q (approxTrans i j)).2.interval i j
  exact ⟨e,e.eqH⟩

end Rule

end RangeH.Marks.Clock
