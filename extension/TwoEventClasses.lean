import extension.TwoEventRoute

/- Control walks between the two finite lists of possible deletions.
   The relation only has to be deterministic on classes, and only
   when the two transitions exist. -/
namespace RangeH.Marks.Clock.TwoEvent.History
namespace Classes

abbrev Rel := Word → Word → Prop
structure Predicts (R E : Rel) : Prop where
  eq : Equivalence E
  next : ∀ ⦃p q r s⦄, E p q → R p r → R q s → E r s

def rev (R : Rel) : Rel := fun p q => R q p

variable {R E F : Rel} {p q r s : Word} {P Q : List Word}

def Covers (E : Rel) (xs : List Word) (p : Word) := ∃ x ∈ xs, E x p

private theorem trace (e : Predicts R E) (h : Path R p q) :
    ∃ xs, (∀ t, E p t → Covers E xs t ∨ E q t) ∧
      ∀ u v, Covers E xs u → R u v → Covers E xs v ∨ E q v := by
  induction h with
  | refl =>
    refine ⟨[],fun _ k => .inr k,?_⟩
    rintro _ _ ⟨_,a,_⟩
    cases a
  | @head a b c k _ i =>
    obtain ⟨xs,f,g⟩ := i
    have ext {u} (h : Covers E xs u ∨ E c u) : Covers E (a::xs) u ∨ E c u := by
      rcases h with ⟨_,m,t⟩|t
      · exact .inl ⟨_,List.mem_cons_of_mem _ m,t⟩
      exact .inr t
    refine ⟨a::xs,fun _ t => .inl ⟨a,List.mem_cons_self ..,t⟩,?_⟩
    rintro u v ⟨x,m,t⟩ j
    rcases List.mem_cons.mp m with rfl|l
    · exact ext (f v (e.next t k j))
    exact ext (g u v ⟨_,l,t⟩ j)

private theorem cycle (e : Predicts R E) (q : Word) :
    ∃ ys, (∀ s, E q s → Covers E ys s) ∧
      ∀ u v, Covers E ys u → R u v → Path R v q → Covers E ys v := by
  by_cases h : ∃ u v, E q u ∧ R u v ∧ Path R v q
  · obtain ⟨u,v,h,k,l⟩ := h
    obtain ⟨xs,f,g⟩ := trace e l
    have add {t} (w : Covers E xs t ∨ E q t) : Covers E (q::xs) t := by
      rcases w with ⟨_,m,r⟩|r
      · exact ⟨_,List.mem_cons_of_mem _ m,r⟩
      exact ⟨_,List.mem_cons_self ..,r⟩
    refine ⟨q::xs,fun _ r => add (.inr r),?_⟩
    rintro a b ⟨x,m,t⟩ j _
    rcases List.mem_cons.mp m with rfl|r
    · exact add (f b (e.next (e.eq.trans (e.eq.symm h) t) k j))
    exact add (g a b ⟨_,r,t⟩ j)
  refine ⟨[q],fun _ t => ⟨q,List.mem_cons_self ..,t⟩,?_⟩
  rintro u v ⟨x,m,t⟩ j w
  obtain rfl := List.mem_singleton.mp m
  exact (h ⟨_,_,t,j,w⟩).elim

private theorem link (h : Path R p q) (k : Path R q r) : Path R p r := by
  induction h with
  | refl => exact k
  | head w _ i => exact .head w (i k)

theorem finite (e : Predicts R E) (p q : Word) :
    ∃ xs, ∀ t, Path R p t → Path R t q → Covers E xs t := by
  by_cases k : Path R p q
  · obtain ⟨xs,f,g⟩ := trace e k
    obtain ⟨ys,j,u⟩ := cycle e q
    have add {t} (w : Covers E xs t ∨ E q t) : Covers E (xs++ys) t := by
      rcases w with ⟨_,m,r⟩|r
      · exact ⟨_,List.mem_append_left _ m,r⟩
      obtain ⟨_,m,v⟩ := j _ r
      exact ⟨_,List.mem_append_right _ m,v⟩
    have walk {a t} (h : Path R a t) (b : Path R t q) :
        Covers E (xs++ys) a → Covers E (xs++ys) t := by
      induction h with
      | refl => exact id
      | @head a c d r l i =>
        rintro ⟨x,m,v⟩
        apply i b
        rcases List.mem_append.mp m with m|m
        · exact add (g a c ⟨_,m,v⟩ r)
        obtain ⟨z,w,y⟩ := u a c ⟨_,m,v⟩ r (link l b)
        exact ⟨z,List.mem_append_right _ w,y⟩
    exact ⟨_,fun _ h b => walk h b (add (f p (e.eq.refl p)))⟩
  exact ⟨[],fun _ h b => (k (link h b)).elim⟩

private theorem back (h : Path R p q) : Path (rev R) q p := by
  induction h with
  | refl => exact .refl
  | head e _ t => exact t.tail e

private theorem union {α : Type} (xs : List α) {P : α → Word → Prop}
    (f : ∀ x, ∃ s, ∀ k, P x k → Covers E s k) :
    ∃ s, ∀ x ∈ xs, ∀ k, P x k → Covers E s k := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs i =>
    obtain ⟨s,h⟩ := f x
    obtain ⟨t,g⟩ := i
    refine ⟨s++t,?_⟩
    intro y m k e
    rcases List.mem_cons.mp m with rfl|l
    · obtain ⟨_,u,v⟩ := h k e
      exact ⟨_,List.mem_append_left _ u,v⟩
    obtain ⟨_,u,v⟩ := g _ l k e
    exact ⟨_,List.mem_append_right _ u,v⟩

theorem palette (e : Predicts R E) (P Q : List Word) :
    ∃ xs, ∀ k, Between R P Q k → Covers E xs k := by
  have each (p : Word) : ∃ s, ∀ k, Path R p k ∧ (∃ q ∈ Q, Path R k q) → Covers E s k := by
    obtain ⟨s,h⟩ := union (E := E) Q (P := fun q k => Path R p k ∧ Path R k q)
      (fun q => by
        obtain ⟨s,f⟩ := finite e p q
        exact ⟨s,fun _ v => f _ v.1 v.2⟩)
    exact ⟨s,by rintro k ⟨a,q,b,c⟩; exact h _ b k ⟨a,c⟩⟩
  obtain ⟨s,h⟩ := union P each
  exact ⟨s,by rintro k ⟨⟨p,a,b⟩,c⟩; exact h _ a k ⟨b,c⟩⟩

private theorem choose {U : Word → Prop} {xs : List Word}
    (h : ∀ k, U k → Covers E xs k)
    (w : ∀ m, ∃ k, U k ∧ m ≤ Operand.fuel k) :
    ∃ t, ∀ m, ∃ k, U k ∧ E t k ∧ m ≤ Operand.fuel k := by
  induction xs generalizing U with
  | nil =>
    obtain ⟨k,a,_⟩ := w 0
    obtain ⟨_,e,_⟩ := h _ a
    cases e
  | cons a xs i =>
    by_cases v : ∀ m, ∃ k, U k ∧ E a k ∧ m ≤ Operand.fuel k
    · exact ⟨a,v⟩
    have b : ∃ m, ¬ ∃ k, U k ∧ E a k ∧ m ≤ Operand.fuel k :=
      Classical.byContradiction fun t => v (fun m => Classical.byContradiction fun r => t ⟨m,r⟩)
    obtain ⟨m,r⟩ := b
    obtain ⟨p,d⟩ := i (U := fun k => U k ∧ m ≤ Operand.fuel k) (by
      rintro k ⟨f,g⟩
      obtain ⟨x,e,t⟩ := h _ f
      rcases List.mem_cons.mp e with rfl|l
      · exact (r ⟨k,f,t,g⟩).elim
      exact ⟨x,l,t⟩) (by
        intro n
        obtain ⟨k,a,b⟩ := w (m+n)
        exact ⟨k,⟨a,by omega⟩,by omega⟩)
    exact ⟨p,fun n => by obtain ⟨k,b,c,d⟩ := d n; exact ⟨k,b.1,c,d⟩⟩

theorem fixed {U : Word → Prop} (f : Predicts R E) (g : Predicts (rev R) F)
    (h : ∀ k, U k → Between R P Q k)
    (w : ∀ m, ∃ k, U k ∧ m ≤ Operand.fuel k) :
    ∃ a b, ∀ m, ∃ k, U k ∧ E a k ∧ F b k ∧ m ≤ Operand.fuel k := by
  obtain ⟨xs,i⟩ := palette f P Q
  obtain ⟨ys,j⟩ := palette g Q P
  obtain ⟨a,t⟩ := choose (fun k e => i _ (h k e)) w
  have r (k) (d : U k ∧ E a k) : Covers F ys k := by
    obtain ⟨⟨p,m,l⟩,q,n,v⟩ := h _ d.1
    exact j k ⟨⟨_,n,back v⟩,_,m,back l⟩
  obtain ⟨b,v⟩ := choose r (fun m => by obtain ⟨k,l,e,u⟩ := t m; exact ⟨k,⟨l,e⟩,u⟩)
  exact ⟨a,b,fun m => by obtain ⟨k,l,e,u⟩ := v m; exact ⟨k,l.1,l.2,e,u⟩⟩

/-- Least identification of words making transitions deterministic. -/
inductive Same (R : Rel) : Rel where
  | refl (p : Word) : Same R p p
  | symm {p q : Word} : Same R p q → Same R q p
  | trans {p q r : Word} : Same R p q → Same R q r → Same R p r
  | next {p q r s : Word} : Same R p q → R p r → R q s → Same R r s

theorem canonical (R : Rel) : Predicts R (Same R) :=
  ⟨⟨Same.refl,Same.symm,Same.trans⟩,fun ⦃_ _ _ _⦄ => Same.next⟩

theorem least (h : Same R p q) (f : Predicts R E) : E p q := by
  induction h with
  | refl => exact f.eq.refl _
  | symm _ t => exact f.eq.symm t
  | trans _ _ t u => exact f.eq.trans t u
  | next _ x y t => exact f.next t x y

def ForkWord (c : Aim) (R : Rel) (P Q : List Word) (u v d t : Tm) (h : Word) :=
  ∃ x y a b, Inside u x.raw ∧ Inside v y.raw ∧ Inside d a.raw ∧ Inside t b.raw ∧
    Match Eq x y ∧ Trip P x a ∧ Trip Q y b ∧ Match R b a ∧
    (¬ c.agrees x.raw y.raw a.raw b.raw) ∧ Sol x.raw ∧
    ∃ rs ps qs, Tape x rs ∧ Tape y rs ∧ Tape b ps ∧ Tape a qs ∧
      Pairs R ps qs ∧ Delete Q rs ps ∧ Delete P rs qs ∧
      h ∈ rs ∧ Between (Edge ps qs) P Q h

variable {x y a b : L} {c : Aim}

theorem collision (w : ClosedUnder R) (l : Match Eq x y)
    (p : Trip P x a) (q : Trip Q y b) (r : Match R b a)
    (bad : ¬ c.agrees x.raw y.raw a.raw b.raw) :
    ∃ u, ForkWord c R P Q x.raw y.raw a.raw b.raw u ∧
      ∀ m, ∃ v, ForkWord c R P Q x.raw y.raw a.raw b.raw v ∧
        Same R u v ∧ Same (rev R) u v ∧ m ≤ Operand.fuel v := by
  let U := ForkWord c R P Q x.raw y.raw a.raw b.raw
  have h (k) (d : U k) : Between R P Q k := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ps,qs,_,_,_,_,e,_,_,_,⟨u,i,t⟩,v,j,y⟩ := d
    have lift {s t} (l : Path (Edge ps qs) s t) : Path R s t := by
      induction l with
      | refl => exact .refl
      | head l _ i => exact .head (e.edges.2 _ _ l) i
    exact ⟨⟨_,i,lift t⟩,_,j,lift y⟩
  have un (m) : ∃ k, U k ∧ m ≤ Operand.fuel k := by
    obtain ⟨d,t,u,v,i,j,k,o,f,g,e,s,z,h,rs,ps,qs,t',l,n,x,y,a,b,c,d',g',w⟩ :=
      excursion w l p q r bad m
    exact ⟨_,⟨d,t,u,v,i,j,k,o,f,g,e,s,z,h,rs,ps,qs,l,n,x,y,a,b,c,d',g'⟩,w⟩
  obtain ⟨_,_,v⟩ := fixed (canonical R) (canonical (rev R)) h un
  obtain ⟨u,d,i,j,_⟩ := v 0
  refine ⟨_,d,fun m => ?_⟩
  obtain ⟨k,o,e,s,l⟩ := v m
  exact ⟨_,o,i.symm.trans e,j.symm.trans s,l⟩

theorem separate (w : ClosedUnder R) (l : Match Eq x y)
    (p : Trip P x a) (q : Trip Q y b) (r : Match R b a)
    (bounded : ∀ u, ∃ m, ∀ v, Same R u v → Same (rev R) u v → Operand.fuel v < m)
    (c : Aim) : c.agrees x.raw y.raw a.raw b.raw := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨u,_,h⟩ := collision w l p q r ne
  obtain ⟨m,k⟩ := bounded u
  obtain ⟨v,_,i,j,d⟩ := h m
  exact Nat.not_lt_of_ge d (k v i j)

end Classes
end RangeH.Marks.Clock.TwoEvent.History
