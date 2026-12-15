import extension.TwoEventTrack

/- The marked letter may have entered the head leaf of an arbitrary
   argument. Pick the very same address in the other comparison term. -/
namespace RangeH.Marks.Clock.TwoEvent.Track
open Tm Frontier Words Words.Tree

inductive Cut : Addr → Nat → Tm → Tm → Prop where
  | here (i : Nat) : Cut [] i (v i) bot
  | under {p i x y} : Cut p i x y → Cut (false::p) i (lam x) (lam y)
  | left {p i x y} (a) : Cut p i x y → Cut (false::p) i (ap x a) (ap y a)
  | right {p i x y} (a) : Cut p i x y → Cut (true::p) i (ap a x) (ap a y)

variable {x y z a b d r : Tm} {t u : Tree} {k p : Addr} {i : Nat} {C : Tm → Tm}

theorem Cut.prunes (c : Cut p i y x) : Approx x y := by
  induction c with
  | here => exact blank _
  | under _ h => exact .abs h
  | left _ _ h => exact .app h (.refl _ _)
  | right _ _ h => exact .app (.refl _ _) h

private def clearTree : Tm → Tree
  | v i => leaf i []
  | lam b => abs (clearTree b)
  | ap f t => app (clearTree f) (clearTree t)

private theorem cleared (a) : raw (clearTree a) = a ∧ erase [] (clearTree a) = a := by
  induction a <;> simp_all [clearTree,raw,erase]

theorem Cut.mark (c : Cut p i y x) :
    ∃ t, raw t = y ∧ erase [] t = x ∧ At t p [[]] ∧
      ∀ j w, At t j w → [] ∈ w → j = p := by
  have other {t p w} (e : At t p w) (a : Tm) (k : t = clearTree a) : [] ∉ w := by
    induction e generalizing a with
    | here => cases a <;> simp [clearTree] at k; simp [k]
    | under _ i =>
      cases a <;> simp [clearTree] at k
      exact i _ k
    | left _ i | right _ i =>
      cases a <;> simp [clearTree] at k
      first | exact i _ k.1 | exact i _ k.2
  induction c with
  | here i =>
    refine ⟨leaf i [[]],rfl,by simp [erase],.here ..,?_⟩
    intro j w h _
    cases h
    rfl
  | under _ f =>
    obtain ⟨t,rfl,rfl,a,b⟩ := f
    refine ⟨abs t,rfl,rfl,.under a,?_⟩
    intro j w h e
    cases h with
    | under h => exact congrArg _ (b _ _ h e)
  | left a _ f =>
    obtain ⟨t,rfl,rfl,b,c⟩ := f
    refine ⟨app t (clearTree a),by simp [raw,cleared],by simp [erase,cleared],.left b,?_⟩
    intro j w h e
    cases h with
    | left h => exact congrArg _ (c _ _ h e)
    | right h => exact (other h a rfl e).elim
  | right a _ f =>
    obtain ⟨t,rfl,rfl,b,c⟩ := f
    refine ⟨app (clearTree a) t,by simp [raw,cleared],by simp [erase,cleared],.right b,?_⟩
    intro j w h e
    cases h with
    | right h => exact congrArg _ (c _ _ h e)
    | left h => exact (other h a rfl e).elim

theorem select (s : Slot C) (h : ¬ Sync (C (erase k t)) (C (raw t))) :
    ∃ p i w z, At t p w ∧ k ∈ w ∧ Cut p i (raw t) z ∧ Approx (erase k t) z ∧
      ¬ Sync (C z) (C (raw t)) := by
  induction t generalizing C with
  | leaf j w =>
    by_cases e : k ∈ w
    · simp only [raw,erase,if_pos e] at *
      exact ⟨_,_,_,_,.here j w,e,.here j,.refl _ _,h⟩
    simp [erase,raw,e,Sync.refl] at h
  | abs b i =>
    obtain ⟨_,_,_,_,a,b,c,d,e⟩ := i (s.compose (.abs .hole)) h
    exact ⟨_,_,_,_,.under a,b,.under c,.abs d,e⟩
  | app f a i j =>
    by_cases e : Sync (C (ap (erase k f) (raw a))) (C (ap (raw f) (raw a)))
    · have y : ¬ Sync (C (ap (raw f) (erase k a))) (C (ap (raw f) (raw a))) := by
        intro v
        exact h ((demandRight s (pruning k a)
          (Directed.below ⟨_,_,.refl _,.refl _,pruning k f⟩) v).trans e)
      obtain ⟨_,_,_,_,a,b,c,d,w⟩ := j (s.compose (.right _ .hole)) y
      exact ⟨_,_,_,_,.right a,b,.right _ c,.app (pruning _ _) d,w⟩
    obtain ⟨_,_,_,_,a,b,c,d,w⟩ := i (s.compose (.left .hole _)) e
    exact ⟨_,_,_,_,.left a,b,.left _ c,.app d (pruning _ _),w⟩

private theorem jointOf (h : Approx x y) : Joint y x x := by
  induction h with
  | erase e => exact .right e
  | var => exact .var _
  | abs _ i => exact .abs i
  | app _ _ i j => exact .app i j

private theorem split (h : Cut p i y x) (e : Approx y r) :
    Sync x y ∨ ∃ z, Cut p i r z ∧ Common z y x := by
  induction h generalizing r with
  | here j =>
    cases e with
    | erase d => exact (d (.var _ _)).elim
    | var => exact .inr ⟨_,.here j,.refl _ _,blank _,.left not_sol_bot⟩
  | under h t =>
    cases e with
    | erase d => exact .inl ⟨0,.erase (fun v => d (h.prunes.abs.sol v)) (fun _ => d)⟩
    | abs e =>
      rcases t e with s|⟨_,u,a,b,c⟩
      · exact .inl (s.abs h.prunes)
      exact .inr ⟨_,.under u,.abs a,.abs b,.abs c⟩
  | left _ h t =>
    cases e with
    | erase d => exact .inl ⟨0,.erase
        (fun v => d ((Shape.app h.prunes (.refl _ _)).sol v)) (fun _ => d)⟩
    | app e g =>
      rcases t e with s|⟨_,u,a,b,c⟩
      · exact .inl (s.app h.prunes (.refl _) (.refl _ _))
      exact .inr ⟨_,.left _ u,.app a g,.app b (.refl _ _),.app c (jointOf g)⟩
  | right _ h t =>
    cases e with
    | erase d => exact .inl ⟨0,.erase
        (fun v => d ((Shape.app (.refl _ _) h.prunes).sol v)) (fun _ => d)⟩
    | app g e =>
      rcases t e with s|⟨_,u,a,b,c⟩
      · exact .inl ((Sync.refl _).app (.refl _ _) s h.prunes)
      exact .inr ⟨_,.right _ u,.app g a,.app (.refl _ _) b,.app (jointOf g) c⟩

theorem Cut.transfer (h : Cut p i y x) (e : Approx y r) (d : ¬ Sync x y) :
    ∃ z, Cut p i r z ∧ Approx x z ∧ ¬ Sync z r := by
  obtain ⟨_,a,b⟩ := (split h e).resolve_left d
  exact ⟨_,a,b.1,fun k => d (b.sync e k)⟩

end RangeH.Marks.Clock.TwoEvent.Track
