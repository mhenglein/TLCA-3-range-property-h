import extension.NoMeets

/- A head-spine size is visible in every HNF reached from a marked term.
   Neutral substitutions cannot shorten that size, while reduction from a HNF
   preserves it. This is the arity bound used by the marking construction. -/
namespace RangeH.Marks
open Tm Guard Code Frontier

def span : Tm → Nat
  | v _ => 1
  | ap f _ => span f + 1
  | lam b => span b + 1

theorem spanLeWeight (t : Tm) : span t ≤ weight t := by
  induction t with
  | v i => simp [span, weight]
  | ap f a ihf iha =>
    simp only [span, weight]
    omega
  | lam b ih =>
    simp only [span, weight]
    omega

theorem neutralSpanPos {t} (h : Neutral t) : 1 ≤ span t := by
  induction h with
  | var => simp [span]
  | app _ ih => simp only [span]; omega

theorem neutralRen {t} (h : Neutral t) (r : Nat → Nat) : Neutral (ren r t) := by
  induction h with
  | var => exact .var _
  | app _ ih => exact .app ih

theorem upNeutral (s : Env) (hs : ∀ i, Neutral (s i)) :
    ∀ i, Neutral (up s i) := by
  intro i
  cases i with
  | zero => exact .var _
  | succ i =>
    simpa [up, push, wk] using neutralRen (hs i) Nat.succ

theorem neutralSub {t} (h : Neutral t) (s : Env)
    (hs : ∀ i, Neutral (s i)) : Neutral (sub s t) := by
  induction h with
  | var i => exact hs i
  | app _ ih => exact .app ih

theorem neutralSpanSub {t} (h : Neutral t) (s : Env)
    (hs : ∀ i, Neutral (s i)) : span t ≤ span (sub s t) := by
  induction h with
  | var i =>
    simpa only [span, sub] using neutralSpanPos (hs i)
  | app _ ih =>
    simpa only [span, sub] using Nat.add_le_add_right ih 1

theorem hnfSub {t} (h : Hnf t) (s : Env)
    (hs : ∀ i, Neutral (s i)) : Hnf (sub s t) := by
  have aux : ∀ {u : Tm}, Hnf u → ∀ (r : Env),
      (∀ i, Neutral (r i)) → Hnf (sub r u) := by
    intro u q
    induction q with
    | neu n =>
      intro r hr
      exact .neu (neutralSub n r hr)
    | @abs b q ih =>
      intro r hr
      exact .abs (ih (up r) (upNeutral r hr))
  exact aux h s hs

theorem hnfSpanSub {t} (h : Hnf t) (s : Env)
    (hs : ∀ i, Neutral (s i)) : span t ≤ span (sub s t) := by
  have aux : ∀ {u : Tm}, Hnf u → ∀ (r : Env),
      (∀ i, Neutral (r i)) → span u ≤ span (sub r u) := by
    intro u q
    induction q with
    | neu n =>
      intro r hr
      exact neutralSpanSub n r hr
    | @abs b q ih =>
      intro r hr
      simpa only [span, sub] using
        Nat.add_le_add_right (ih (up r) (upNeutral r hr)) 1
  exact aux h s hs

theorem neutralSpanPar {a b} (h : Neutral a) (p : Par a b) :
    span a = span b := by
  have aux : ∀ {a b}, Neutral a → Par a b → span a = span b := by
    intro a b h
    induction h generalizing b with
    | var i =>
      intro p
      cases p
      rfl
    | @app f x h ih =>
      intro p
      cases p with
      | ap hf hx =>
        simpa only [span] using congrArg (fun n => n + 1) (ih hf)
      | beta hb hx => cases h
  exact aux h p

theorem spanPar {a b} (h : Hnf a) (p : Par a b) :
    span a = span b := by
  have aux : ∀ {a b}, Hnf a → Par a b → span a = span b := by
    intro a b h
    induction h generalizing b with
    | neu n =>
      intro p
      exact neutralSpanPar n p
    | abs h ih =>
      intro p
      cases p with
      | lam p =>
        simpa only [span] using congrArg (fun n => n + 1) (ih p)
  exact aux h p

theorem spanRed {a b} (h : Hnf a) (r : Red a b) :
    span a = span b := by
  induction r with
  | refl => rfl
  | step p r ih =>
    exact (spanPar h p).trans (ih (h.par p))

theorem markedSpan {t u h : Tm} {k : Nat} (s : Env)
    (hs : ∀ i, Neutral (s i))
    (r : Red t (lam (sub s u))) (f : Found t k)
    (d : Red u h) (q : Hnf h) : span h ≤ k := by
  obtain ⟨a, ra, qa, ea⟩ := f.correct
  obtain ⟨z, az, lz⟩ := ra.join r
  have dh : Red (sub s u) (sub s h) := d.mapSub (fun _ => .refl _)
  have qsub : Hnf (sub s h) := hnfSub q s hs
  have lsub : Hnf (lam (sub s h)) := .abs qsub
  obtain ⟨w, zw, lw⟩ := lz.join dh.lam
  have aw : Red a w := az.trans zw
  have eas : span a = span (lam (sub s h)) :=
    (spanRed qa aw).trans (spanRed lsub lw).symm
  have hsle : span h ≤ span (sub s h) := hnfSpanSub q s hs
  have hale : span h ≤ span a := by
    rw [eas]
    simp only [span] at *
    omega
  exact Nat.le_trans hale (by simpa [ea] using spanLeWeight a)

end RangeH.Marks

#print axioms RangeH.Marks.markedSpan
