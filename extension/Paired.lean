import extension.Support

/- Follow the same redex choices in a pruning and its enlargement.
   Inside an unsolvable lower subtree both sides may reduce freely. -/
namespace RangeH.Marks
open Tm Frontier

inductive Paired : Tm → Tm → Tm → Tm → Prop where
  | var (i) : Paired (v i) (v i) (v i) (v i)
  | abs {a b c d} : Paired a b c d → Paired (lam a) (lam b) (lam c) (lam d)
  | app {a b c d w x y z} : Paired a b c d → Paired w x y z →
      Paired (ap a w) (ap b x) (ap c y) (ap d z)
  | beta {a b c d w x y z} : Paired a b c d → Paired w x y z →
      Paired (ap (lam a) w) (ap (lam b) x) (inst c y) (inst d z)
  | erase {a b c d} : (¬ Sol a) → Par a c → Par b d → Paired a b c d

variable {a b c d x y z w : Tm}

theorem Paired.par (h : Paired a b c d) : Par a c ∧ Par b d := by
  induction h with
  | var => exact ⟨.var _,.var _⟩
  | abs _ ih => exact ⟨.lam ih.1,.lam ih.2⟩
  | app _ _ ih ik => exact ⟨.ap ih.1 ik.1,.ap ih.2 ik.2⟩
  | beta _ _ ih ik => exact ⟨.beta ih.1 ik.1,.beta ih.2 ik.2⟩
  | erase _ p q => exact ⟨p,q⟩

theorem Paired.shape (h : Paired a b c d) : Approx a b ∧ Approx c d := by
  induction h with
  | var => exact ⟨.var _,.var _⟩
  | abs _ ih => exact ⟨.abs ih.1,.abs ih.2⟩
  | app _ _ ih ik => exact ⟨.app ih.1 ik.1,.app ih.2 ik.2⟩
  | beta _ _ ih ik => exact ⟨.app (.abs ih.1) ik.1,ih.2.plug ik.2⟩
  | erase u p _ => exact ⟨.erase u (by simp),.erase (fun s => u (s.back p.red)) (by simp)⟩

theorem Paired.mapRen (h : Paired a b c d) (r) :
    Paired (ren r a) (ren r b) (ren r c) (ren r d) := by
  induction h generalizing r with
  | var => exact .var _
  | abs _ ih => exact .abs (ih _)
  | app _ _ ih ik => exact .app (ih _) (ik _)
  | beta _ _ ih ik => rw [ren_inst,ren_inst]; exact .beta (ih _) (ik _)
  | erase u p q => exact .erase (fun s => u (Sol.pullRen s)) (p.mapRen _) (q.mapRen _)

private theorem liftMap {s t r l : Env} (e : ∀ i, Paired (s i) (t i) (r i) (l i)) :
    ∀ i, Paired (up s i) (up t i) (up r i) (up l i)
  | 0 => .var _
  | i+1 => (e i).mapRen Nat.succ

theorem Paired.mapSub (h : Paired a b c d) {s t r l : Env}
    (e : ∀ i, Paired (s i) (t i) (r i) (l i)) :
    Paired (sub s a) (sub t b) (sub r c) (sub l d) := by
  induction h generalizing s t r l with
  | var => exact e _
  | abs _ ih => exact .abs (ih (liftMap e))
  | app _ _ ih ik => exact .app (ih e) (ik e)
  | beta _ _ ih ik =>
    rw [sub_inst,sub_inst]
    exact .beta (ih (liftMap e)) (ik e)
  | erase u p q =>
    exact .erase (fun k => u (Sol.pull k)) (p.mapSub (fun i => (e i).par.1))
      (q.mapSub (fun i => (e i).par.2))

theorem Paired.plug (h : Paired a b c d) (k : Paired w x y z) :
    Paired (inst a w) (inst b x) (inst c y) (inst d z) := by
  apply h.mapSub
  intro i
  cases i with
  | zero => exact k
  | succ i => exact .var i

/-- Complete the two triangles with synchronized choices. -/
theorem Paired.finish (h : Paired a b c d) : Paired c d (pass a) (pass b) := by
  induction h with
  | var => exact .var _
  | erase u p q =>
    exact .erase (fun s => u (s.back p.red)) (Par.complete_of_par p) (Par.complete_of_par q)
  | abs _ ih => exact .abs ih
  | beta _ _ ih ik => exact ih.plug ik
  | app h k ih ik =>
    cases h with
    | var => exact .app ih ik
    | app => exact .app ih ik
    | beta => exact .app ih ik
    | abs =>
      cases ih with
      | abs h => exact .beta h ik
      | erase u p q =>
        cases p with | lam p =>
        cases q with | lam q =>
        exact .erase (fun s => u s.left) (.beta p ik.par.1) (.beta q ik.par.2)
    | erase u p q =>
      exact .erase (fun s => u (s.left.back p.red))
        (Par.complete_of_par (.ap p k.par.1)) (Par.complete_of_par (.ap q k.par.2))

theorem Paired.passes (h : Paired a b c d) (n) :
    Paired (RangeH.passes n a) (RangeH.passes n b)
      (RangeH.passes n c) (RangeH.passes n d) := by
  induction n generalizing a b c d with
  | zero => exact h
  | succ n ih => exact ih h.finish.finish

theorem Paired.twin (h : Paired a b c d) (e : Twin a b) : Twin c d := by
  have uns {a b c d} (h : Paired a b c d) (u : ¬ Sol a) (v : true = true → ¬ Sol b) :
      Twin c d :=
    .erase (fun s => u (s.back h.par.1.red)) (fun i s => v i (s.back h.par.2.red))
  induction h with
  | var => exact .var _
  | erase u p q => exact uns (.erase u p q) u (fun _ s => u (e.flip.sol s))
  | abs h ih =>
    cases e with
    | abs e => exact .abs (ih e)
    | erase u v => exact uns (.abs h) u v
  | app h k ih ik =>
    cases e with
    | app e f => exact .app (ih e) (ik f)
    | erase u v => exact uns (.app h k) u v
  | beta h k ih ik =>
    cases e with
    | erase u v => exact uns (.beta h k) u v
    | app e f =>
      cases e with
      | abs e => exact (ih e).plug (ik f)
      | erase u v => exact uns (.beta h k) (fun s => u s.left) (fun i s => v i s.left)

/-- Synchronous agreement survives either direction of a paired step.
    Forward transport preserves the number of complete developments.
    Backward transport adds at most one. -/
theorem Paired.sync (h : Paired a b c d) : Sync a b ↔ Sync c d := by
  constructor
  · rintro ⟨n,k⟩
    exact ⟨n,(h.passes n).twin k⟩
  rintro ⟨n,k⟩
  exact ⟨n+1,(h.finish.passes n).twin k⟩

theorem pairRefl (e : Approx a b) : Paired a b a b := by
  induction e with
  | var => exact .var _
  | erase u _ => exact .erase u (.refl _) (.refl _)
  | abs _ ih => exact .abs ih
  | app _ _ ih ik => exact .app ih ik

theorem pairDevelop (e : Approx a b) : Paired a b (pass a) (pass b) :=
  (pairRefl e).finish

/-- A simultaneous match can be made before the computation of the
    surrounding term. No condition on capture or duplication is needed. -/
theorem Sync.context {f : Tm → Tm}
    (step : ∀ ⦃a b c d⦄, Paired a b c d → Paired (f a) (f b) (f c) (f d))
    (twin : ∀ ⦃a b⦄, Twin a b → Twin (f a) (f b))
    (e : Approx a b) (p : Sync a b) : Sync (f a) (f b) := by
  obtain ⟨n,h⟩ := p
  induction n generalizing a b with
  | zero => exact ⟨0,twin h⟩
  | succ n ih =>
    exact (step (pairDevelop e)).sync.mpr (ih (passesApprox e 1) h)

theorem Sync.abs (p : Sync a b) (e : Approx a b) : Sync (lam a) (lam b) :=
  Sync.context (f := lam) (fun _ _ _ _ h => .abs h) (fun _ _ h => .abs h) e p

theorem Sync.app (p : Sync a b) (e : Approx a b) (q : Sync x y) (d : Approx x y) :
    Sync (ap a x) (ap b y) :=
  (Sync.context (f := fun t => ap t x)
    (fun _ _ _ _ h => .app h (pairRefl (.refl _ _))) (fun _ _ h => .app h (.refl _ _)) e p).trans
    (Sync.context (f := ap b) (fun _ _ _ _ h => .app (pairRefl (.refl _ _)) h)
      (fun _ _ h => .app (.refl _ _) h) d q)

theorem Sync.subst (p : Sync a b) (e : Approx a b) (s : Env) :
    Sync (sub s a) (sub s b) :=
  Sync.context (f := sub s) (fun _ _ _ _ h => h.mapSub (fun _ => pairRefl (.refl _ _)))
    (fun _ _ h => h.mapSub (fun _ => .refl _ _)) e p

theorem Support.parts (k : Support (ap a b) (ap a b)) (s : Sol (ap a b)) :
    Support a a ∧ Support b b := by
  constructor
  · refine ⟨.refl _ _,.refl _,?_⟩
    intro x e p
    have h := k.minimal (.app e (.refl _ _)) (p.app e (.refl _) (.refl _ _))
    cases h with
    | erase _ v => exact (v rfl s).elim
    | app h _ => exact forgetTwin (Twin.flip h)
  refine ⟨.refl _ _,.refl _,?_⟩
  intro x e p
  have h := k.minimal (.app (.refl _ _) e) ((Sync.refl _).app (.refl _ _) p e)
  cases h with
  | erase _ v => exact (v rfl s).elim
  | app _ h => exact forgetTwin (Twin.flip h)

end RangeH.Marks
