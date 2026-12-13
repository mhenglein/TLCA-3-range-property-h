import extension.NoMeets
import extension.MeetBound

open RangeH RangeH.Tm RangeH.Frontier RangeH.Spaced RangeH.Meets

-- Closed program and all representatives, with the exact induced order.
example : ∃ p : Trail, Doubleton p.xi ∧ ∃ f, Closed f ∧ ExactRange f 7 ∧
    (∀ x, Red (ap f x) (tests p x)) ∧
    (∀ i, Closed (input i) ∧ Closed (val p i) ∧ H (ap f (input i)) (val p i)) ∧
    (∀ i j, H (val p i) (val p j) ↔ i = j) ∧
    (∀ i j, Below (val p i) (val p j) ↔ ∀ c, marked i c → marked j c) ∧
    (∀ x, Closed x → ∃ i, H (ap f x) (val p i)) ∧
    AntisymmetricImage f ∧ ¬ HasMeets f ∧ ¬ HasJoins f := by
  obtain ⟨p,_,two,f,h⟩ := construct
  exact ⟨p,two,f,h.closed,h.exact,h.reduce,fun i => ⟨inputClosed i,valClosed p i,h.hits i⟩,
    valEq p,valOrder p,h.covers,h.antisymmetric,h.noMeets,h.noJoins⟩

-- All four comparisons hold. No output can lie between the two pairs.
example : ∃ f, ExactRange f 7 ∧
    (∀ i, i = 1 ∨ i = 2 →
      Below (ap f (input i)) (ap f (input 5)) ∧ Below (ap f (input i)) (ap f (input 6))) ∧
    ¬ ∃ m, Closed m ∧ Below (ap f (input 1)) (ap f m) ∧ Below (ap f (input 2)) (ap f m) ∧
      Below (ap f m) (ap f (input 5)) ∧ Below (ap f m) (ap f (input 6)) := by
  obtain ⟨_,_,_,f,h⟩ := construct
  exact ⟨f,h.exact,fun _ => h.cross,h.noInterpolation⟩

-- The meet must itself be attained. All lower bounds are outputs too.
example : ¬ ∀ (f : Tm) (n : Nat), ExactRange f n →
    ∀ x y, Closed x → Closed y → ∃ m, Closed m ∧ ∀ z, Closed z →
      (Below (ap f z) (ap f m) ↔ Below (ap f z) (ap f x) ∧ Below (ap f z) (ap f y)) :=
  notUniversalMeets

example {n : Nat} {f : Tm} (r : ExactRange f n) (small : n ≤ 4) : HasMeets f :=
  Classical.byContradiction fun h => Nat.not_le_of_gt (Nat.lt_succ_of_le small) (meetSizeBound r h)
