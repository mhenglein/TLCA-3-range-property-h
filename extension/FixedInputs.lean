import extension.Comparison

/- One fixed pair of inputs suffices if the program need not itself
   have finite range. No restriction to a larger equality theory. -/
namespace RangeH.Marks
open Tm Frontier

variable {a b : Tm}

/-- The fresh variable n switches on all the replacements, including
    those under binders. It is applied locally to the target subterm. -/
private theorem switchBody (e : Approx a b) {n} (cb : Bdd n b) :
    ∃ d, Bdd (n+1) d ∧
      (∀ s : Env, (∀ i, i < n → s i = v i) → s n = bot → H (sub s d) a) ∧
      (∀ s : Env, (∀ i, i < n → s i = v i) → s n = ident → H (sub s d) b) := by
  induction e generalizing n with
  | var i =>
    exact ⟨v i,Nat.lt_succ_of_lt cb,fun _ h _ => by rw [sub,h i cb]; exact .refl _,
      fun _ h _ => by rw [sub,h i cb]; exact .refl _⟩
  | @erase x y u _ =>
    have bound : Bdd (n+1) y := by
      simpa only [ren_id] using cb.mapRen (r := id) (m := n+1)
        (fun _ h => Nat.lt_succ_of_lt h)
    refine ⟨ap (v n) y,⟨Nat.lt_succ_self _,bound⟩,?_,?_⟩
    · intro s h lo
      rw [sub,sub,lo]
      exact (H.botApp _).trans (H.toBot u).symm
    · intro s h hi
      rw [sub,sub,hi,cb.fix h]
      exact H.beta (v 0) _
  | app _ _ ih ik =>
    obtain ⟨d,cd,l,r⟩ := ih cb.1
    obtain ⟨t,ct,u,w⟩ := ik cb.2
    exact ⟨ap d t,⟨cd,ct⟩,fun s h e => .app (l s h e) (u s h e),
      fun s h e => .app (r s h e) (w s h e)⟩
  | abs _ ih =>
    obtain ⟨d,cd,l,r⟩ := ih (n := n+1) cb
    have lift {s : Env} (h : ∀ i, i < n → s i = v i) : ∀ i, i < n+1 → up s i = v i := by
      intro i k
      cases i with
      | zero => rfl
      | succ i =>
        change wk (s i) = _
        rw [h i (Nat.lt_of_succ_lt_succ k)]; rfl
    refine ⟨lam d,cd,?_,?_⟩
    · intro s h e
      exact .abs (l _ (lift h) (by change wk (s n) = _; rw [e]; exact co.weak _))
    · intro s h e
      exact .abs (r _ (lift h) (by change wk (s n) = _; rw [e]; exact ci.weak _))

/-- With the upper term closed, one closed program suffices to realize
    the pair up to H at the fixed inputs Ω and I. -/
theorem fixedInputs (cb : Closed b) : Below a b ↔
    ∃ f, Closed f ∧ H (ap f bot) a ∧ H (ap f ident) b := by
  constructor
  · intro h
    obtain ⟨_,_,p,q,e⟩ := h.directed
    obtain ⟨d,cd,l,r⟩ := switchBody e (q.bdd cb)
    exact ⟨lam d,cd,(H.beta d bot).trans ((l (push bot v) (by omega) rfl).trans p.eqH.symm),
      (H.beta d ident).trans ((r (push ident v) (by omega) rfl).trans q.eqH.symm)⟩
  · rintro ⟨f,_,l,r⟩
    exact (Below.congr l r).mp (.app (.refl _) (.least _))

theorem reverseCriterion : AntisymmetricH ↔
    ∀ f, Closed f → Below (ap f ident) (ap f bot) → H (ap f ident) (ap f bot) := by
  refine ⟨fun h f _ p => h _ _ p (.app (.refl _) (.least _)),fun h => closedCriterion.mpr ?_⟩
  intro a b _ cb l r
  obtain ⟨f,cf,x,y⟩ := (fixedInputs cb).mp l
  exact x.symm.trans ((h f cf ((Below.congr y x).mpr r)).symm.trans y)

/-- Replacing I by a fresh variable would make the test too weak.
    The directed certificate below a closed term already supplies a
    closed H-representative, so all substitutions have the same value. -/
theorem openTest {f} (cf : Closed f) (h : Below (ap f (v 0)) (ap f bot)) :
    ∀ x y, H (ap f x) (ap f y) := by
  obtain ⟨g,cg,p,_⟩ := (fixedInputs (a := ap f (v 0)) (b := ap f bot) ⟨cf,co⟩).mp h
  have eq (x) : H (ap g bot) (ap f x) := by
    have e := p.uniform (push x v)
    rw [sub,sub,cg.fixed,co.fixed,cf.fixed] at e
    exact e
  exact fun x y => (eq x).symm.trans (eq y)

end RangeH.Marks
