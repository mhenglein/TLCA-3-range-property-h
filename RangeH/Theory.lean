import RangeH.Generic

namespace RangeH
open Tm

/-- Least congruence on all terms containing β and the unsolvable equations.
No η rule, extensionality or infinitary rule. -/
inductive H : Tm → Tm → Prop where
  | refl (a) : H a a
  | symm {a b} : H a b → H b a
  | trans {a b c} : H a b → H b c → H a c
  | app {a b c d} : H a b → H c d → H (ap a c) (ap b d)
  | abs {a b} : H a b → H (lam a) (lam b)
  | beta (b x) : H (ap (lam b) x) (inst b x)
  | uns {a b} : (¬ Sol a) → (¬ Sol b) → H a b

variable {a b c d : Tm}

theorem Par.eqH (r : Par a b) : H a b := by
  induction r with
  | var => exact .refl _
  | ap _ _ h k => exact .app h k
  | lam _ h => exact .abs h
  | beta _ _ h k => exact .trans (.app (.abs h) k) (.beta _ _)

theorem Red.eqH (r : Red a b) : H a b := by
  induction r with
  | refl => exact .refl _
  | step p _ k => exact .trans p.eqH k

theorem Twin.eqH (p : Twin a b) : H a b := by
  induction p with
  | var => exact .refl _
  | app _ _ h k => exact .app h k
  | abs _ h => exact .abs h
  | erase h k => exact .uns h (k rfl)

def Join (a b : Tm) : Prop := ∃ x y, Red a x ∧ Red b y ∧ Twin x y

theorem Join.trans (h : Join a b) (k : Join b c) : Join a c := by
  obtain ⟨x,y,p,q,e⟩ := h
  obtain ⟨u,v,r,s,f⟩ := k
  obtain ⟨w,t,z⟩ := q.join r
  obtain ⟨i,px,wx⟩ := e.flip.copy t
  obtain ⟨j,sv,wv⟩ := f.copy z
  exact ⟨i,j,p.trans px,s.trans sv,wx.flip.trans wv⟩

/-- Finite β reduction, followed by structural comparison modulo
unsolvable subterms, suffices to decide the shape of every H proof. -/
theorem H.join (h : H a b) : Join a b := by
  induction h with
  | refl => exact ⟨_,_,.refl _,.refl _,Shape.refl _ _⟩
  | symm _ ih =>
    obtain ⟨_,_,p,q,e⟩ := ih
    exact ⟨_,_,q,p,e.flip⟩
  | trans _ _ ih ik => exact ih.trans ik
  | app _ _ ih ik =>
    obtain ⟨_,_,p,q,e⟩ := ih
    obtain ⟨_,_,r,s,f⟩ := ik
    exact ⟨_,_,p.ap r,q.ap s,.app e f⟩
  | abs _ ih =>
    obtain ⟨_,_,p,q,e⟩ := ih
    exact ⟨_,_,p.lam,q.lam,.abs e⟩
  | beta b x => exact ⟨_,_,.beta b x,.refl _,Shape.refl _ _⟩
  | uns h g => exact ⟨_,_,.refl _,.refl _,.erase h (fun _ => g)⟩

theorem Join.eqH (h : Join a b) : H a b := by
  obtain ⟨_,_,p,q,e⟩ := h
  exact p.eqH.trans (e.eqH.trans q.eqH.symm)

theorem H.sol (h : H a b) (ha : Sol a) : Sol b := by
  obtain ⟨_,_,p,q,e⟩ := h.join
  exact (e.sol (ha.fwd p)).back q

theorem H.eqSol (h : H a b) : Sol a ↔ Sol b := ⟨h.sol,h.symm.sol⟩

theorem H.mapRen (h : H a b) (r) : H (ren r a) (ren r b) := by
  obtain ⟨_,_,p,q,e⟩ := h.join
  exact Join.eqH ⟨_,_,p.mapRen r,q.mapRen r,e.mapRen r⟩

theorem H.uniform (h : H a b) (s : Env) : H (sub s a) (sub s b) := by
  obtain ⟨_,_,p,q,e⟩ := h.join
  exact Join.eqH ⟨_,_,p.mapSub (s := s) (r := s) (fun _ => .refl _),
    q.mapSub (s := s) (r := s) (fun _ => .refl _),
    e.mapSub (s := s) (r := s) (fun _ => Shape.refl _ _)⟩

theorem H.mapSub (h : H a b) {s r : Env} (hs : ∀ i, H (s i) (r i)) :
    H (sub s a) (sub r b) := by
  refine (h.uniform s).trans ?_
  clear h
  induction b generalizing s r with
  | v i => exact hs i
  | ap _ _ ih ik => exact .app (ih hs) (ik hs)
  | lam _ ih =>
    apply H.abs
    apply ih (s := up s) (r := up r)
    intro i
    cases i with
    | zero => exact .refl _
    | succ i => exact (hs i).mapRen Nat.succ

theorem H.neBot : ¬ H ident bot := fun h => not_sol_bot (h.sol sol_ident)

theorem H.toBot (p : ¬ Sol a) : H a bot := .uns p not_sol_bot

theorem H.botApp (x) : H (ap bot x) bot :=
  H.toBot (fun h => not_sol_bot h.left)

end RangeH
