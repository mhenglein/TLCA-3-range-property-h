import extension.TwoEventLinks

/- One arm suffices. Read lambda names only at the end of
   that arm and at actual firings along it. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index.Origin
open RangeH.Marks.Clock.TwoEvent.History.L

def slots : L → List Nat
  | v _ _ => []
  | ap _ f a => slots f ++ slots a
  | lam p b => tag p.log :: slots b

def available (x : L) := [0,1,3,4] ++ slots x

def Independent (P : List Word) (x : L) :=
  (available x).Nodup ∧ ∀ p ∈ P, tag p ∉ available x

variable {x y a b : L} {P Q : List Word} {es : Edges} {i j k : Nat} {k' : Word} {c : Aim}

theorem sublists {R} (h : Match R x y) :
    (links x y |>.map Prod.fst).Sublist (slots x) ∧
    (links x y |>.map Prod.snd).Sublist (slots y) := by
  have dead {a b : L} (s : ¬ Sol a.raw) : links a b = [] := by
    cases a <;> cases b <;> simp [links,s]
  induction h with
  | erase s => simp [dead s]
  | var => simp [links,slots]
  | abs _ _ i =>
    rw [links]
    split
    · exact ⟨.cons_cons _ i.1,.cons_cons _ i.2⟩
    simp
  | app _ _ _ i j =>
    rw [links]
    split
    · simp only [List.map_append,slots]
      exact ⟨i.1.append j.1,i.2.append j.2⟩
    simp

private theorem unique {α β : Type} {s : List α} {f : α → β} {x y : α}
    (d : (s.map f).Nodup) (i : x ∈ s) (j : y ∈ s) (e : f x = f y) : x = y := by
  induction s with
  | nil => cases i
  | cons a s t =>
    obtain ⟨n,k⟩ := List.nodup_cons.mp d
    rcases List.mem_cons.mp i with rfl|l <;> rcases List.mem_cons.mp j with rfl|r
    · rfl
    · exact (n (List.mem_map.mpr ⟨_,r,e.symm⟩)).elim
    · exact (n (List.mem_map.mpr ⟨_,l,e⟩)).elim
    exact t k l r

private theorem independentLeft (h : Independent Q b)
    (u : (es.map Prod.fst).Sublist (available b)) (z : tag k' ∈ Q.map tag)
    (w : Exit (graph es) i (tag k')) : False := by
  obtain ⟨_,_,_,e,_,rfl|⟨_,f,n,_⟩⟩ := w
  · obtain ⟨_,p,t⟩ := List.mem_map.mp z
    exact h.2 _ p (t.symm ▸ u.subset (List.mem_map.mpr ⟨_,e,rfl⟩))
  exact n (congrArg Prod.snd (unique (h.1.sublist u) e f rfl))

private theorem independentRight (h : Independent P a)
    (u : (es.map Prod.snd).Sublist (available a)) (z : tag k' ∈ P.map tag)
    (w : Exit (flip (graph es)) i (tag k')) : False := by
  obtain ⟨_,_,_,e,_,rfl|⟨_,f,n,_⟩⟩ := w
  · obtain ⟨_,p,t⟩ := List.mem_map.mp z
    exact h.2 _ p (t.symm ▸ u.subset (List.mem_map.mpr ⟨_,e,rfl⟩))
  exact n (congrArg Prod.fst (unique (h.1.sublist u) e f rfl))

theorem one (l : Match Eq x y) (p : Trip P x a) (q : Trip Q y b)
    (r : Approx b.raw a.raw) (v : Typed x) (w : Typed y)
    (d : Independent P a ∨ Independent Q b) (c : Aim) :
    c.agrees x.raw y.raw a.raw b.raw := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,_,_,e,_,f,i,j⟩ := both l p q r v w bad 0
  obtain ⟨u,t⟩ := sublists (forcedMatch r)
  rcases d with d|d
  · apply independentRight d _ (List.mem_map.mpr ⟨_,e,rfl⟩) i
    rw [List.map_append]
    exact (List.Sublist.refl _).append t
  apply independentLeft d _ (List.mem_map.mpr ⟨_,f,rfl⟩) j
  rw [List.map_append]
  exact (List.Sublist.refl _).append u

end RangeH.Marks.Clock.TwoEvent.History.Index.Origin
