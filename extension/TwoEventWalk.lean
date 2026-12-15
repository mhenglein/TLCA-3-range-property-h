import extension.TwoEventIndices

/- Connecting matched occurrences gives a partially defined,
   increasing injection. Every nontrivial component is a path,
   traversed in strict time order on the source list. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index

def Order (up : Bool) (i j : Nat) := if up then i < j else j < i

def Arrow (n : Nat) (f g : Nat → Nat) (i j : Nat) :=
  ∃ k, k < n ∧ f k = i ∧ g k = j

inductive Walk (up : Bool) (n : Nat) (f g : Nat → Nat) : Nat → Nat → Prop where
  | nil (i) : Walk up n f g i i
  | cons {i j k} : Order up i j → Arrow n f g i j → Walk up n f g j k → Walk up n f g i k

structure Map (n r : Nat) (f : Nat → Nat) : Prop where
  inc : ∀ ⦃i j⦄, i < j → j < n → f i < f j
  bound : ∀ ⦃i⦄, i < n → f i < r

variable {i j k n r a b : Nat} {up : Bool} {f g : Nat → Nat}

theorem Walk.snoc (w : Walk up n f g i j) (e : Order up j k) (h : Arrow n f g j k) :
    Walk up n f g i k := by
  induction w with
  | nil => exact .cons e h (.nil _)
  | cons l u _ t => exact .cons l u (t e h)

theorem Walk.rev (w : Walk up n f g i j) : Walk (!up) n g f j i := by
  induction w with
  | nil => exact .nil _
  | cons l u _ t =>
    obtain ⟨_,h,p,q⟩ := u
    exact t.snoc (by cases up <;> exact l) ⟨_,h,q,p⟩

theorem Walk.ordered (w : Walk up n f g i j) : i = j ∨ Order up i j := by
  induction w with
  | nil => exact .inl rfl
  | cons l _ _ t =>
    rcases t with rfl|v
    · exact .inr l
    exact .inr (by cases up <;> simp [Order] at * <;> omega)

private theorem keepOrder (s : Map n r f) (t : Map n r g) (h : Order up i j)
    (u : Arrow n f g i j) (v : Arrow n f g j k) : Order up j k := by
  obtain ⟨a,x,rfl,rfl⟩ := u
  obtain ⟨b,y,z,rfl⟩ := v
  rcases Nat.lt_trichotomy a b with l|l|l
  · have := s.inc l y
    have := t.inc l y
    cases up <;> simp [Order] at * <;> omega
  · subst b
    cases up <;> simp [Order] at * <;> omega
  have := s.inc l x
  have := t.inc l x
  cases up <;> simp [Order] at * <;> omega

private def room (up : Bool) (r j : Nat) := if up then r-j else j

private theorem forward (s : Map n r f) (t : Map n r g) (h : Order up i j)
    (e : Arrow n f g i j) :
    ∃ k, k < r ∧ Walk up n f g j k ∧ (∀ l, l < n → f l ≠ k) := by
  generalize d : room up r j = m
  induction m using Nat.strongRecOn generalizing i j with
  | ind m ih =>
    have bound : j < r := by obtain ⟨_,l,_,rfl⟩ := e; exact t.bound l
    by_cases q : ∃ l, l < n ∧ f l = j
    · obtain ⟨l,p,w⟩ := q
      have v : Arrow n f g j (g l) := ⟨l,p,w,rfl⟩
      have a := keepOrder s t h e v
      have z : room up r (g l) < m := by
        cases up <;> simp only [room,Order] at * <;> simp at * <;> omega
      obtain ⟨_,x,y,b⟩ := ih _ z a v rfl
      exact ⟨_,x,.cons a v y,b⟩
    exact ⟨j,bound,.nil _,fun l p e => q ⟨l,p,e⟩⟩

theorem surround (s : Map n r f) (t : Map n r g) (h : Order up i j)
    (e : Arrow n f g i j) :
    ∃ a b, a < r ∧ b < r ∧ (∀ l, l < n → g l ≠ a) ∧ (∀ l, l < n → f l ≠ b) ∧
      Walk up n f g a i ∧ Walk up n f g j b := by
  obtain ⟨b,d,jb,v⟩ := forward s t h e
  have w : Arrow n g f j i := by obtain ⟨l,x,y,z⟩ := e; exact ⟨l,x,z,y⟩
  have rev : Order (!up) j i := by cases up <;> exact h
  obtain ⟨a,c,ia,y⟩ := forward t s rev w
  have k := ia.rev
  rw [Bool.not_not] at k
  exact ⟨a,b,c,d,y,v,k,jb⟩

def Fixed (n : Nat) (f g : Nat → Nat) (i : Nat) := Arrow n f g i i

variable {rs ps qs P Q : List Word} {x y z v : L}

theorem Record.map (q : Record P x y rs ps f) :
    Map ps.length rs.length f := ⟨q.inc,q.range⟩

/-- The two endpoints are actual omissions. The central
    position is retained on both projections. -/
theorem route (s : Record Q x y rs ps f) (t : Record P z v rs qs g)
    (l : ps.length = qs.length) (k : i < rs.length)
    (a : item rs i ∉ Q) (b : item rs i ∉ P) (c : ¬ Fixed ps.length f g i) :
    ∃ up u w, u < rs.length ∧ w < rs.length ∧
      (∀ j, j < qs.length → g j ≠ u) ∧ (∀ j, j < ps.length → f j ≠ w) ∧
      item rs u ∈ P ∧ item rs w ∈ Q ∧ Order up u i ∧ Order up i w ∧
      Walk up ps.length f g u i ∧ Walk up ps.length f g i w := by
  have h : ∃ j, j < ps.length ∧ f j = i := by
    apply Classical.byContradiction
    intro d
    exact a (s.skipped k fun j h e => d ⟨j,h,e⟩)
  obtain ⟨j,d,p⟩ := h
  have ne : i ≠ g j := fun e => c ⟨j,d,p,e.symm⟩
  have o : ∃ up, Order up i (g j) :=
    (Nat.lt_or_gt_of_ne ne).elim (fun z => ⟨true,z⟩) (fun z => ⟨false,z⟩)
  obtain ⟨up,q⟩ := o
  have m : Map ps.length rs.length g := l.symm ▸ t.map
  have e : Arrow ps.length f g i (g j) := ⟨j,d,p,rfl⟩
  obtain ⟨u,w,v',x',y',z',j',a'⟩ := surround s.map m q e
  have r : ∀ j, j < qs.length → g j ≠ u := by rw [← l]; exact y'
  have k' := t.skipped v' r
  have l' := s.skipped x' z'
  have iw := Walk.cons q e a'
  exact ⟨_,_,_,v',x',r,z',k',l',
    j'.ordered.resolve_left (by rintro rfl; exact b k'),
    iw.ordered.resolve_left (by rintro rfl; exact a l'),j',iw⟩

end RangeH.Marks.Clock.TwoEvent.History.Index
