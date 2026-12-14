import extension.NestedDemand

/- The original computation remains unchanged. For the termination
   argument use a second term t. Keep a pruning z common to x and t
   which agrees with x inside the current context. -/
namespace RangeH.Marks.Clock
open L Frontier
namespace Events

variable {C : Tm → Tm} {x y z t u v f g a b : L} {m n i j : Nat}
  {p q r : Rank} {c : Mode} {rs ps : List Rank}

theorem linkTrans (e : Link Eq x y) (d : Link Eq y z) : Link Eq x z := by
  induction e generalizing z with
  | erase h => exact .erase h
  | var _ h =>
    cases d with
    | erase k => exact .erase k
    | var _ k => exact .var _ (h.trans k)
  | abs h k i =>
    cases d with
    | erase d => exact .erase (fun s => d ((Shape.abs k.raw).sol s))
    | abs d e => exact .abs ⟨h.1.trans d.1,h.2⟩ (i e)
  | app h l k i j =>
    cases d with
    | erase d => exact .erase (fun s => d ((Shape.app l.raw k.raw).sol s))
    | app d e w => exact .app (h.trans d) (i e) (j w)

def Shadow (C : Tm → Tm) (x t : L) :=
  ∃ z, Link Eq z x ∧ Link Eq z t ∧ Sync (C z.raw) (C x.raw)

theorem Shadow.refl (C x) : Shadow C x x := ⟨_,identical _,identical _,.refl _⟩

theorem Shadow.along (s : Slot C) (l : Link Eq z x) (k : Sol z.raw)
    (h : Sync (C z.raw) (C x.raw)) (r : Run z rs) (d : i ≤ rs.length)
    (w : Shadow id (state z i) u) : Shadow C (state x i) u := by
  obtain ⟨_,e,g,b⟩ := w
  have a := compare stableEq l k r d
  have j := (Focus.along s l.raw k (reached r d) (reached (l.equalRun k r) d)).mp h
  exact ⟨_,linkTrans e a.1,g,(s.sync e.raw b).trans j⟩

def Charge (m : Nat) (x : L) := ∃ d z, Nest m d x z ∧ Required z

theorem Charge.above (e : Charge m x) (l : Link Eq x y) (s : Sol x.raw) : Charge m y := by
  obtain ⟨_,_,h,w⟩ := e
  obtain ⟨_,u,_,p⟩ := h.same l s
  exact ⟨_,_,u,w.mono (h.live s) p⟩

def Quiet (m : Nat) (x : L) :=
  m ≤ height (score x 0) → (¬ IdentityCall x.raw) → ¬ Charge m x

def Descent (m : Nat) (u t : L) :=
  u = t ∨ Relation.TransGen (Skip m) u t

theorem Descent.extend (d : Descent m u t) (w : Relation.TransGen (Skip m) v u) :
    Relation.TransGen (Skip m) v t := by
  rcases d with rfl|d
  · exact w
  exact w.trans d

theorem Descent.prepend (d : Descent m u t) (w : Relation.TransGen (Skip m) t v) :
    Relation.TransGen (Skip m) u v := by
  rcases d with rfl|d
  · exact w
  exact d.trans w

def Advance (m : Nat) (t : L) := ∀ ⦃x rs⦄, Link Eq x t → Sol x.raw → Run x rs →
  0 < rs.length → Quiet m x →
  ∃ i u, 0 < i ∧ i ≤ rs.length ∧ Relation.TransGen (Skip m) u t ∧ Shadow id (state x i) u

theorem forward (s : Slot C) (l : Link Eq z x) (k : Sol z.raw)
    (h : Sync (C z.raw) (C x.raw)) (w : Link Eq z t)
    (r : Run x rs) (p : 0 < rs.length) (q : Quiet m x) (e : Advance m t) :
    ∃ i u, 0 < i ∧ i ≤ rs.length ∧ Relation.TransGen (Skip m) u t ∧ Shadow C (state x i) u := by
  obtain ⟨ps,d⟩ := runExists k
  cases (l.equalRun k d).unique r
  have a : Quiet m z := by
    intro b ni j
    rw [(compare stableEq l k d (Nat.zero_le _)).2 p] at b
    obtain ⟨_,p⟩ := get d p
    have r := Parts.structural l.raw k p.turn
    exact q b (fun c => ni ((r.identity k).mpr c)) (j.above l k)
  obtain ⟨i,u,g,b,v,m⟩ := e w k d p a
  exact ⟨_,_,g,b,v,Shadow.along s l k h d b m⟩

/-- Follow all of a run whose high events carry no required call.
    The induction argument is needed only on the second terms. -/
theorem quietRun (l : Link Eq x t) (k : Sol x.raw) (r : Run x rs)
    (q : ∀ i, i < rs.length → Quiet m (state x i))
    (e : ∀ u, Descent m u t → Advance m u) :
    ∃ u, Descent m u t ∧ Shadow id (state x rs.length) u := by
  have aux (n i) (b : i ≤ rs.length) (h : rs.length ≤ n+i)
      {u} (d : Descent m u t) (v : Shadow id (state x i) u) :
      ∃ u, Descent m u t ∧ Shadow id (state x rs.length) u := by
    induction n generalizing i u with
    | zero =>
      have eq : i = rs.length := by omega
      exact ⟨_,d,eq ▸ v⟩
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le b with a|rfl
      · obtain ⟨ps,j,g⟩ := tail r b
        obtain ⟨z,f,w,y⟩ := v
        have kz : Sol z.raw := (Sync.eqH y).symm.sol (k.fwd (located r b))
        obtain ⟨i',u',p,t',g',v'⟩ :=
          forward .hole f kz y w j (by omega) (q _ a) (e _ d)
        exact ih (i+i') (by omega) (by omega) (.inr (d.extend g')) (by rw [add]; exact v')
      exact ⟨_,d,v⟩
  exact aux rs.length 0 (Nat.zero_le _) (by omega) (.inl rfl) ⟨_,identical x,l,.refl _⟩

end Events

end RangeH.Marks.Clock
