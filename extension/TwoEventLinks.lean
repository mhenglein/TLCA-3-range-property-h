import extension.TwoEventTags

/- Build one edge for each live pair of lambdas in the final
   comparison. Four reserved loops handle empty words, brackets
   and nonbinders. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index.Origin
open RangeH.Marks.Clock.TwoEvent.History.L

abbrev Edges := List (Nat × Nat)
def reserved : Edges := [(0,0),(1,1),(3,3),(4,4)]
def graph (es : Edges) : Graph := fun i j => (i,j) ∈ es
def Link (es : Edges) (u v : Word) :=
  (u = [] ↔ v = []) ∧ graph (reserved ++ es) (tag u) (tag v)

open Classical in
noncomputable def links : L → L → Edges
  | lam p x, lam q y =>
    if Sol (lam p x).raw then (tag p.log,tag q.log) :: links x y else []
  | ap p f a, ap _ g b =>
    if Sol (ap p f a).raw then links f g ++ links a b else []
  | _,_ => []

variable {es : Edges} {x y a b : L} {P Q : List Word} {c : Aim}

theorem linkClosed (es) : ClosedUnder (Link es) := by
  refine ⟨⟨Iff.rfl,List.mem_cons_self ..⟩,?_,?_⟩
  · intro p q u v h k
    refine ⟨by simp only [List.append_eq_nil_iff,h.1,k.1],?_⟩
    by_cases e : u = []
    · rw [k.1.mp e,e,List.append_nil,List.append_nil]
      exact h.2
    rw [tagAppend p (List.length_pos_iff.mpr e),
      tagAppend q (List.length_pos_iff.mpr (mt k.1.mpr e))]
    exact k.2
  intro p q _ c
  have h (a b : Nat) (w : Word) : tag (a :: (w ++ [b])) = b := by
    change tag ((a::w) ++ [b]) = b
    rw [tagAppend (w := [b]) _ (by simp)]
    rfl
  cases c <;> simp [Link,graph,tick,reserved,h]

private theorem valid {u v : Word} (p : 0 < u.length) (q : 0 < v.length)
    (h : (tag u,tag v) ∈ reserved ++ es) : Link es u v :=
  ⟨iff_of_false (List.ne_nil_of_length_pos p) (List.ne_nil_of_length_pos q),h⟩

theorem linked {R} (m : Match R x y) (l : Typed x) (r : Typed y) (e : links x y ⊆ es) :
    Match (Link es) x y := by
  induction m with
  | erase h => exact .erase h
  | @var p q i _ =>
    change tag p.log = 4 at l
    change tag q.log = 4 at r
    exact .var _ (valid (by have := Typed.rich (x := v p i) l; exact this)
      (by have := Typed.rich (x := v q i) r; exact this) (by simp [l,r,reserved]))
  | @abs p q f g _ _ i =>
    by_cases h : Sol (lam p f).raw
    · rw [links,if_pos h] at e
      obtain ⟨v,w⟩ := List.cons_subset.mp e
      exact .abs (valid l.rich.1 r.rich.1 (List.mem_append_right _ v)) (i l.2 r.2 w)
    exact .erase h
  | @app p q f g a b _ _ _ i j =>
    by_cases h : Sol (ap p f a).raw
    · rw [links,if_pos h] at e
      exact .app (valid l.rich.1 r.rich.1 (by simp [l.1,r.1,reserved]))
        (i l.2.1 r.2.1 (List.Subset.trans (List.subset_append_left ..) e))
        (j l.2.2 r.2.2 (List.Subset.trans (List.subset_append_right ..) e))
    exact .erase h

theorem both (l : Match Eq x y) (p : Trip P x a) (q : Trip Q y b)
    (r : Approx b.raw a.raw) (v : Typed x) (w : Typed y)
    (bad : ¬ c.agrees x.raw y.raw a.raw b.raw) (n : Nat) :
    ∃ h, n ≤ Operand.fuel h ∧ Conflict tag (graph (reserved ++ links b a)) P Q h := by
  let es := reserved ++ links b a
  have z := linked (forcedMatch r) (w.red q) (v.red p) (List.Subset.refl _)
  refine necessary (vs := es.map Prod.fst ++ es.map Prod.snd) l p q r v.rich w.rich bad tag
    (fun _ _ h => (h _ (linkClosed _) z).2) ?_ n
  intro i j h
  exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩),
    List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)⟩

end RangeH.Marks.Clock.TwoEvent.History.Index.Origin
