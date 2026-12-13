import extension.Five

open RangeH RangeH.Tm RangeH.Frontier RangeH.Spaced RangeH.Marks

-- The whole five-element range, including its comparisons on H-classes.
example : ∃ f, Closed f ∧ ExactRange f 5 ∧ AntisymmetricImage f ∧
    ¬ HasMeets f ∧ ¬ HasJoins f ∧
    ∃ v : Fin 5 → Tm, (∀ i, Closed (v i)) ∧
      (∀ i, ∃ x, Closed x ∧ H (ap f x) (v i)) ∧
      (∀ x, Closed x → ∃ i, H (ap f x) (v i)) ∧
      (∀ i j, H (v i) (v j) ↔ i = j) ∧
      (∀ i j, Below (v i) (v j) ↔
        i.val = 0 ∨ i = j ∨ (i.val ≤ 2 ∧ 3 ≤ j.val)) := by
  obtain ⟨f,v,p⟩ := finiteOrders (diagram 5 (Nat.le_refl _))
  obtain ⟨m,j⟩ := p.failure (diagramGap 5 (Nat.le_refl _))
  exact ⟨f,p.closed,p.exact,p.antisymmetric,m,j,v,p.values,p.hits,p.covers,p.equal,p.order⟩

-- Expand the original meet condition, with no assumption of antisymmetry.
example (n : Nat) :
    (∃ f, ExactRange f n ∧ ¬ (∀ x y, Closed x → Closed y → ∃ m, Closed m ∧
      ∀ z, Closed z → (Below (ap f z) (ap f m) ↔
        Below (ap f z) (ap f x) ∧ Below (ap f z) (ap f y)))) ↔ 5 ≤ n :=
  meetSpectrum n

-- Both directions, including the possible empty index type. The list
-- only certifies finiteness and may have repeated entries.
example {α : Type} (l : List α) (full : ∀ a, a ∈ l) (r : α → α → Prop)
    (refl : ∀ a, r a a) (trans : ∀ {a b c}, r a b → r b c → r a c)
    (anti : ∀ {a b}, r a b → r b a → a = b) :
    (∃ f, Closed f ∧ ∃ w : α → Tm, (∀ a, Closed (w a)) ∧
      (∀ x, Closed x → ∃ a, H (ap f x) (w a)) ∧
      (∀ a, ∃ x, Closed x ∧ H (ap f x) (w a)) ∧
      (∀ a b, H (w a) (w b) ↔ a = b) ∧
      (∀ a b, Below (w a) (w b) ↔ r a b)) ↔ ∃ z, ∀ a, r z a :=
  orderSpectrum l full r refl trans anti

-- A single closed program really reduces to the displayed construction.
example {α : Type} (l : List α) (a : α) (full : ∀ a, a ∈ l)
    (t : α → Tm) (ct : ∀ a, Closed (t a)) :
    ∃ p f, Closed p ∧ Closed f ∧
      (∀ x, Red (ap f x) (ap p (lam (ap (wk x) (tuple l (fun i => ap (v 0) (t i))))))) ∧
      H (ap f bot) (ap p bot) ∧
      (∀ i, ∃ x, Closed x ∧ H (ap f x) (ap p (token (t i)))) ∧
      (∀ x, Closed x → H (ap f x) (ap p bot) ∨ ∃ i, H (ap f x) (ap p (token (t i)))) ∧
      (∀ i, ¬ Below (ap p (token (t i))) (ap p bot)) ∧
      (∀ i j, Below (ap p (token (t i))) (ap p (token (t j))) ↔ Below (t i) (t j)) := by
  obtain ⟨p,f,h⟩ := family l full a ct
  exact ⟨p.xi,f,p.closedXi,h.closed,h.run,h.bottom,h.hit,h.cover,
    fun i => aboveBottom p (ct i),fun i j => imageOrder p (ct i) (ct j)⟩
