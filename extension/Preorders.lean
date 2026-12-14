import extension.Comparison

/- A conditional classification. The hypothesis that the least point is
   unique refers to equality of points, before taking any quotient. -/
namespace RangeH.Marks
open Tm Guard Code Frontier

variable {α : Type}

/-- Realize the relation on the given points, counting H-classes. -/
def Occurs (r : α → α → Prop) :=
  ∃ f, Closed f ∧ ∃ w : α → Tm, (∀ a, Closed (w a)) ∧
    (∀ x, Closed x → ∃ a, H (ap f x) (w a)) ∧
    (∀ a, ∃ x, Closed x ∧ H (ap f x) (w a)) ∧
    (∀ a b, H (w a) (w b) ↔ a = b) ∧
    (∀ a b, Below (w a) (w b) ↔ r a b)

variable {r : α → α → Prop}

/-- A pair comparable both ways gives a second coordinate that records
    the name of each point without imposing any extra inequalities. -/
theorem preorderTags (all : List α) (full : ∀ a, a ∈ all)
    (refl : ∀ a, r a a) (trans : ∀ {a b c}, r a b → r b c → r a c)
    {u v : Tm} (cu : Closed u) (cv : Closed v) (uv : Below u v) (vu : Below v u)
    (ne : ¬ H u v) :
    ∃ t : α → Tm, (∀ a, Closed (t a)) ∧ (∀ a b, H (t a) (t b) → a = b) ∧
      (∀ a b, Below (t a) (t b) ↔ r a b) := by
  classical
  let name (a j : α) := if j = a then u else v
  let row (a j : α) := box (bit (r j a)) (name a j)
  refine ⟨fun a => tuple all (row a),?_,?_,?_⟩
  · intro a
    apply tupleClosed
    intro j
    exact boxBdd (bitClosed _) (by unfold name; split <;> assumption)
  · intro a b h
    obtain ⟨s,_,read⟩ := selector (full a)
    have e : H (row a a) (row b a) :=
      (read (row a)).eqH.symm.trans ((H.app (.refl s) h).trans (read (row b)).eqH)
    have g : H (name a a) (name b a) :=
      (projR _ _).eqH.symm.trans ((H.app e (.refl _)).trans (projR _ _).eqH)
    apply Classical.byContradiction
    intro d
    exact ne (by simpa only [name,if_pos rfl,if_neg d] using g)
  · intro a b
    constructor
    · intro h
      have l := tupleReflect (u := row a) (v := row b) h (full a)
      exact (bitOrder _ _).mp l.project.1 (refl a)
    · intro h
      apply tupleBelow (u := row a) (v := row b)
      intro j
      refine Below.pair ((bitOrder _ _).mpr (fun e => trans e h)) ?_
      unfold name
      split <;> split <;> first | exact uv | exact vu | exact .refl _

/-- Marked selection realizes the tags at all nonleast points. The
    program on Ω supplies the remaining point. -/
private theorem occursOfTags (all : List α) (full : ∀ a, a ∈ all)
    (z : α) (least : ∀ a, r z a) (only : ∀ a, r a z → a = z)
    {b} (hb : b ≠ z) {t : α → Tm} (ct : ∀ a, Closed (t a))
    (sep : ∀ a b, H (t a) (t b) → a = b) (ord : ∀ a b, Below (t a) (t b) ↔ r a b) :
    Occurs r := by
  classical
  let nz (a : α) := if a = z then b else a
  have nonzero (a : α) : nz a ≠ z := by unfold nz; split <;> assumption
  obtain ⟨p,f,g⟩ := family all full b (t := fun i => t (nz i)) (fun _ => ct _)
  let w (a : α) := ap p.xi (if a = z then bot else token (t a))
  have zero : w z = ap p.xi bot := by simp only [w,if_true]
  have other {a : α} (d : a ≠ z) : w a = ap p.xi (token (t a)) := by
    simp only [w,if_neg d]
  refine ⟨f,g.closed,w,?_,?_,?_,?_,?_⟩
  · intro a
    by_cases e : a = z
    · rw [e,zero]; exact ⟨p.closedXi,co⟩
    rw [other e]; exact ⟨p.closedXi, tokenClosed (ct a)⟩
  · intro x cx
    rcases g.cover x cx with h|⟨a,h⟩
    · exact ⟨z,by rw [zero]; exact h⟩
    · exact ⟨nz a,by rw [other (nonzero a)]; exact h⟩
  · intro a
    by_cases e : a = z
    · rw [e,zero]; exact ⟨bot,co,g.bottom⟩
    rw [other e]
    have d : nz a = a := if_neg e
    simpa only [d] using g.hit a
  · intro a c
    refine ⟨fun h => ?_,by rintro rfl; exact .refl _⟩
    by_cases e : a = z <;> by_cases d : c = z
    · exact e.trans d.symm
    · rw [e,zero,other d] at h
      exact (aboveBottom p (ct c) (.eq h.symm)).elim
    · rw [d,zero,other e] at h
      exact (aboveBottom p (ct a) (.eq h)).elim
    · rw [other e,other d] at h
      exact sep a c ((imageH p (ct a) (ct c)).mp h)
  · intro a c
    by_cases e : a = z
    · rw [e,zero]
      exact ⟨fun _ => least c,fun _ => .app (.refl _) (.least _)⟩
    rw [other e]
    by_cases d : c = z
    · rw [d,zero]
      exact ⟨fun h => (aboveBottom p (ct a) h).elim,fun l => (e (only a l)).elim⟩
    rw [other d]
    exact (imageOrder p (ct a) (ct c)).trans (ord a c)

/-- Under the unique-least hypothesis, the only possible obstruction
    beyond the partial-order theorem is ambient antisymmetry itself. -/
theorem uniqueLeastSpectrum (all : List α) (full : ∀ a, a ∈ all)
    (refl : ∀ a, r a a) (trans : ∀ {a b c}, r a b → r b c → r a c)
    (z : α) (least : ∀ a, r z a) (only : ∀ a, r a z → a = z) :
    Occurs r ↔ (AntisymmetricH → ∀ a b, r a b → r b a → a = b) := by
  constructor
  · rintro ⟨_,_,w,_,_,_,sep,ord⟩ h a b l k
    exact (sep a b).mp (h (w a) (w b) ((ord a b).mpr l) ((ord b a).mpr k))
  · intro h
    have pos (anti : ∀ a b, r a b → r b a → a = b) : Occurs r :=
      (orderSpectrum all full r refl trans (fun {_ _} => anti _ _)).mpr ⟨z,least⟩
    by_cases s : AntisymmetricH
    · exact pos (h s)
    by_cases nz : ∃ b, b ≠ z
    · obtain ⟨b,hb⟩ := nz
      apply Classical.byContradiction
      intro bad
      apply s
      apply closedCriterion.mpr
      intro u v cu cv l k
      apply Classical.byContradiction
      intro ne
      obtain ⟨_,ct,sep,ord⟩ := preorderTags all full refl trans cu cv l k ne
      exact bad (occursOfTags all full z least only hb ct sep ord)
    have e (a) : a = z := Classical.byContradiction fun n => nz ⟨a,n⟩
    exact pos (fun a b _ _ => (e a).trans (e b).symm)

/-- A single prescribed size n ≥ 3 tests the global question. If it
    fails, realize a least point with all n-1 other points tied. -/
theorem sizeCriterion (n : Nat) (hn : 3 ≤ n) :
    AntisymmetricH ↔ ∀ f, ExactRange f n → Spaced.AntisymmetricImage f := by
  refine ⟨fun h _ _ _ _ _ _ => h _ _,fun test => ?_⟩
  apply Classical.byContradiction
  intro bad
  let z : Fin n := ⟨0,by omega⟩
  let r (i j : Fin n) := i = z ∨ j ≠ z
  have occ : Occurs r := by
    apply (uniqueLeastSpectrum (List.ofFn id) (fun _ => by simp) _ _ z _ _).mpr
    · intro h; exact (bad h).elim
    · intro i; exact Classical.em _
    · intro i j k l q
      rcases l with h|h
      · exact .inl h
      exact .inr (q.resolve_left h)
    · intro i; exact .inl rfl
    · intro i h; exact h.resolve_right (fun p => p rfl)
  obtain ⟨f,cf,w,_,cover,hit,sep,ord⟩ := occ
  have ex : ExactRange f n :=
    ⟨cf,w,hit,fun i j d h => d ((sep i j).mp h),cover⟩
  let i : Fin n := ⟨1,by omega⟩
  let j : Fin n := ⟨2,by omega⟩
  obtain ⟨x,cx,hx⟩ := hit i
  obtain ⟨y,cy,hy⟩ := hit j
  have ij := (Below.congr hx hy).mpr ((ord i j).mpr (.inr (by simp [j,z])))
  have ji := (Below.congr hy hx).mpr ((ord j i).mpr (.inr (by simp [i,z])))
  have eq := (sep i j).mp (hx.symm.trans ((test f ex x y cx cy ij ji).trans hy))
  exact (by simp [i,j] at eq)

end RangeH.Marks
