import extension.TwoEventHistory

/- Keep the actual operator histories in a complete run. An
   excursion between the two reductions uses edges from one pair
   of matched runs, in the direction of the final comparison. -/
namespace RangeH.Marks.Clock.TwoEvent.History

inductive Tape : L → List Word → Prop where
  | stop {x} : (∀ v, ¬ Turn x.raw v) → Tape x []
  | next {x y p ps} : Pop x p y → Tape y ps → Tape x (p::ps)

inductive Delete (P : List Word) : List Word → List Word → Prop where
  | nil : Delete P [] []
  | keep {p ps qs} : Delete P ps qs → Delete P (p::ps) (p::qs)
  | skip {p ps qs} : p ∈ P → Delete P ps qs → Delete P (p::ps) qs

inductive Pairs (R : Word → Word → Prop) : List Word → List Word → Prop where
  | nil : Pairs R [] []
  | next {p q ps qs} : R p q → Pairs R ps qs → Pairs R (p::ps) (q::qs)

variable {R : Word → Word → Prop} {x y z t u : L} {p q : Word}
  {ps qs rs P Q : List Word} {m n : Nat}

theorem tapeExists (h : Sol x.raw) : ∃ ps, Tape x ps := by
  obtain ⟨n,t,l,e⟩ := completeExists h
  clear h
  induction n generalizing x with
  | zero => cases l; exact ⟨_,.stop e⟩
  | succ _ i =>
    cases l with | next h k =>
    obtain ⟨_,_,w,rfl⟩ := labelTurn h rfl
    obtain ⟨_,p⟩ := i k
    exact ⟨_,.next w p⟩

theorem Tape.sublist (h : Trip P x y) (s : Sol x.raw) (a : Tape x ps) (b : Tape y qs) :
    Delete P ps qs := by
  induction a generalizing y qs with
  | stop d =>
    cases b with
    | stop => exact .nil
    | next h' => exact (noTurn h.raw s d _ h'.turn).elim
  | next p _ i =>
    have k := s.fwd p.turn.red
    rcases h.projectEvent p with ⟨v,w⟩|⟨_,g,w,_⟩
    · exact .skip v (i w k b)
    cases b with
    | stop d => exact (d _ g.turn).elim
    | next q r =>
      obtain ⟨rfl,rfl⟩ := g.unique q
      exact .keep (i w k r)

theorem Tape.matching (a : Tape x ps) (s : Sol x.raw) (w : ClosedUnder R)
    (h : Match R x y) : ∃ qs, Tape y qs ∧ Pairs R ps qs := by
  induction a generalizing y with
  | @stop x d =>
    have l : Complete 0 x.raw x.raw := ⟨.nil _,d⟩
    obtain ⟨_,⟨e,k⟩,_⟩ := l.matching h.raw s
    cases e
    exact ⟨_,.stop k,.nil⟩
  | next p _ i =>
    obtain ⟨_,_,q,k,r⟩ := h.pop w s p
    obtain ⟨_,g,e⟩ := i (s.fwd p.turn.red) r
    exact ⟨_,.next q g,.next k e⟩

theorem Pairs.same (h : Pairs Eq ps qs) : ps = qs := by
  induction h with
  | nil => rfl
  | next e _ i => rw [e,i]

/-- Use just the actual edges of these two lists. -/
def Edge (ps qs : List Word) (p q : Word) := (p,q) ∈ ps.zip qs

theorem Pairs.edges (h : Pairs R ps qs) :
    Pairs (Edge ps qs) ps qs ∧ ∀ p q, Edge ps qs p q → R p q := by
  have aux {ps qs} (h : Pairs R ps qs) {a b} (l : ∀ p q, Edge ps qs p q → Edge a b p q) :
      Pairs (Edge a b) ps qs := by
    induction h with
    | nil => exact .nil
    | next _ _ i =>
      exact .next (l _ _ (List.mem_cons_self ..)) (i (fun _ _ k => l _ _ (List.mem_cons_of_mem _ k)))
  refine ⟨aux h (fun _ _ e => e),?_⟩
  induction h with
  | nil => simp [Edge]
  | next h _ i =>
    intro p q e
    cases List.mem_cons.mp e with
    | inl k => cases k; exact h
    | inr k => exact i p q k

private def count (f : Word → Bool) : List Word → Nat
  | [] => 0
  | p::ps => (if f p then 1 else 0) + count f ps

private theorem Delete.le (h : Delete P ps qs) (f : Word → Bool) :
    count f qs ≤ count f ps := by
  induction h with
  | nil => exact Nat.le_refl _
  | keep _ i => rw [count,count]; omega
  | skip _ _ i => rw [count]; omega

private theorem Delete.equal (h : Delete P ps qs) {f : Word → Bool}
    (l : ∀ p ∈ P, f p = false) : count f qs = count f ps := by
  induction h with
  | nil => rfl
  | keep _ i => rw [count,count,i]
  | skip e _ i => simp [count,l _ e,i]

private theorem Pairs.counted (h : Pairs R ps qs) {f : Word → Bool}
    (l : ∀ p q, R p q → f p = true → f q = true) :
    count f ps ≤ count f qs ∧ (count f ps = count f qs → ps.map f = qs.map f) := by
  induction h with
  | nil => simp [count]
  | @next p q ps qs h _ i =>
    obtain ⟨e,k⟩ := i
    have := l p q h
    simp only [count,List.map,List.cons.injEq]
    cases a : f p <;> cases b : f q <;> simp [a,b] at this ⊢ <;> first | omega | exact ⟨e,k⟩

private theorem aligned (a : Delete Q rs ps) (b : Delete P rs qs)
    (h : Pairs R ps qs) {f : Word → Bool} (l : ∀ p q, R p q → f p = true → f q = true)
    (small : ∀ p ∈ Q, f p = false) :
    ps.map f = qs.map f ∧ count f ps = count f rs ∧ count f qs = count f rs := by
  obtain ⟨e,k⟩ := h.counted l
  have j := a.equal small
  have := b.le f
  exact ⟨k (by omega),j,by omega⟩

inductive Path (R : Word → Word → Prop) : Word → Word → Prop where
  | refl {a} : Path R a a
  | head {a b c} : R a b → Path R b c → Path R a c

theorem Path.tail (h : Path R p q) {r : Word} (k : R q r) : Path R p r := by
  induction h with
  | refl => exact .head k .refl
  | head e _ i => exact .head e (i k)

/-- A point lies on a directed walk from a possible deletion on
    the first path to a possible deletion on the second. -/
def Between (R : Word → Word → Prop) (P Q : List Word) (v : Word) :=
  (∃ p ∈ P, Path R p v) ∧ (∃ q ∈ Q, Path R v q)

private theorem reach (a : Delete Q rs ps) (b : Delete P rs qs)
    (h : Pairs R ps qs) :
    ∃ f : Word → Bool, ps.map f = qs.map f ∧ count f ps = count f rs ∧
      count f qs = count f rs ∧ ∀ w, f w = false → Between R P Q w := by
  classical
  let pre (p : Word) := ∃ q ∈ Q, Path R p q
  let post (q : Word) := ∃ p ∈ P, Path R p q
  let u (p) := decide (¬ pre p)
  let v (q) := decide (¬ post q)
  have inc : ∀ p q, R p q → u p = true → u q = true := by
    intro p q e i
    simp only [u,decide_eq_true_eq] at i ⊢
    rintro ⟨w,l,k⟩
    exact i ⟨_,l,k.head e⟩
  have dec : ∀ p q, R q p → v p = true → v q = true := by
    intro p q e i
    simp only [v,decide_eq_true_eq] at i ⊢
    rintro ⟨w,l,k⟩
    exact i ⟨_,l,k.tail e⟩
  have su (p) (l : p ∈ Q) : u p = false := by
    have : pre p := ⟨p,l,.refl⟩
    simp [u,this]
  have sv (p) (l : p ∈ P) : v p = false := by
    have : post p := ⟨p,l,.refl⟩
    simp [v,this]
  have flip : Pairs (fun p q => R q p) qs ps := by
    clear a b
    induction h with
    | nil => exact .nil
    | next e _ i => exact .next e i
  obtain ⟨x,x₁,x₂⟩ := aligned a b h inc su
  obtain ⟨y,y₂,y₁⟩ := aligned b a flip dec sv
  let f (w) := u w || v w
  have map {ps qs : List Word} (p : ps.map u = qs.map u) (q : ps.map v = qs.map v) :
      ps.map f = qs.map f := by
    induction ps generalizing qs with
    | nil => cases qs <;> simp_all
    | cons w ps i =>
      cases qs with
      | nil => cases p
      | cons z qs =>
        simp only [List.map,List.cons.injEq] at p q ⊢
        exact ⟨by simp [f,p.1,q.1],i p.2 q.2⟩
  have same {S ws : List Word} (e : Delete S rs ws)
      (l : count u ws = count u rs) (k : count v ws = count v rs) :
      count f ws = count f rs := by
    clear a b x y x₁ x₂ y₁ y₂
    induction e with
    | nil => rfl
    | keep _ i => rw [count,count] at *; exact congrArg (_ + ·) (i (by omega) (by omega))
    | @skip w _ _ _ e i =>
      have g := e.le u
      have d := e.le v
      rw [count] at l k
      have l' : u w = false := by cases h : u w <;> simp [h] at l ⊢; omega
      have k' : v w = false := by cases h : v w <;> simp [h] at k ⊢; omega
      simp [l',k'] at l k
      rw [count,i l k]; simp [f,l',k']
  refine ⟨f,map x y.symm,same a x₁ y₁,same b x₂ y₂,?_⟩
  intro w t
  simp [f,u,v] at t
  exact ⟨t.2,t.1⟩

/-- Record the prefix ending before the first selected word. -/
inductive Start (m : Nat) : Nat → L → L → Prop where
  | nil (x : L) : Start m 0 x x
  | next {x y z : L} {p : Word} {i : Nat} : Pop x p y → p.length < m → Start m i y z →
      Start m (i+1) x z

theorem Start.turns (h : Start m n x y) : Turns n x.raw y.raw := by
  induction h with
  | nil => exact .nil _
  | next p _ _ i => exact .next p.turn i

theorem Start.path (h : Start m n x y) :
    x = y ∨ Relation.TransGen (Move m) (project y) (project x) := by
  induction h with
  | nil => exact .inl rfl
  | next p l _ i =>
    obtain ⟨_,k,b⟩ := p.shadow
    have t := k.path (Nat.lt_of_le_of_lt b l)
    rcases i with rfl|e
    · exact .inr t
    exact .inr (e.trans t)

theorem Start.matched {a b : L} (e : ClosedUnder R) (h : Match R x y) (s : Sol x.raw)
    (p : Start m n x a) (q : Start m n y b) : Match R a b := by
  induction p generalizing y with
  | nil => cases q; exact h
  | next t _ _ i =>
    obtain ⟨_,_,z,_,k⟩ := h.pop e s t
    cases q with | next p _ q =>
    cases (p.unique z).2
    exact i k (s.fwd t.turn.red) q

private def initial : List Bool → Nat
  | [] => 0
  | b::bs => if b then 0 else initial bs + 1

private theorem cut (a : Tape x ps) (b : Tape y qs) (h : Trip P x y) (s : Sol x.raw)
    {f : Word → Bool} (w : count f qs = count f ps)
    (l : ∀ p ∈ ps, f p = false → p.length < m) :
    ∃ u v, Start m (initial (ps.map f)) x u ∧ Start m (initial (qs.map f)) y v ∧
      Divide P u v := by
  induction a generalizing y qs with
  | stop d =>
    cases b with
    | stop => exact ⟨_,_,.nil _,.nil _,h.finish s d⟩
    | next v => exact (noTurn h.raw s d _ v.turn).elim
  | @next x z p ps t r i =>
    have g := s.fwd t.turn.red
    have small := l p (List.mem_cons_self ..)
    have tail (q) (e : q ∈ ps) := l q (List.mem_cons_of_mem _ e)
    rcases h.projectEvent t with ⟨_,e⟩ | ⟨u,k,e,d⟩
    · have := (r.sublist e g b).le f
      rw [count] at w
      have j : f p = false := by cases a : f p <;> simp [a] at w ⊢; omega
      simp [j] at w
      obtain ⟨_,_,g,h,w⟩ := i b e g w tail
      simp only [List.map,initial,j]
      exact ⟨_,_,.next t (small j) g,h,w⟩
    cases b with
    | stop a => exact (a _ k.turn).elim
    | next v a =>
      obtain ⟨rfl,rfl⟩ := k.unique v
      simp only [List.map,initial]
      cases j : f p with
      | true => exact ⟨_,_,.nil _,.nil _,h,d⟩
      | false =>
        rw [count,count] at w
        obtain ⟨_,_,q,r,c⟩ := i a e g (by omega) tail
        exact ⟨_,_,.next t (small j) q,.next k (small j) r,c⟩

variable {a b : L}

/-- Either an unbounded candidate already occurs on this run, or
    both paths admit matched cuts with all crossed histories short. -/
theorem cuts (w : ClosedUnder R) (l : Match Eq x y) (s : Sol x.raw)
    (p : Trip P x a) (q : Trip Q y b) (r : Match R b a) (m : Nat) :
    (∃ rs ps qs h, Tape x rs ∧ Tape y rs ∧ Tape b ps ∧ Tape a qs ∧
      Pairs R ps qs ∧ Delete Q rs ps ∧ Delete P rs qs ∧
      h ∈ rs ∧ Between (Edge ps qs) P Q h ∧ m ≤ h.length) ∨
    ∃ u v t z i j, Start m i x u ∧ Start m i y v ∧ Start m j a t ∧ Start m j b z ∧
      Divide P u t ∧ Divide Q v z ∧ Match Eq u v ∧ Match R z t := by
  have sb := (l.raw.sol s).fwd q.raw
  obtain ⟨rs,g⟩ := tapeExists s
  obtain ⟨_,d,i⟩ := g.matching s closedEq l
  cases i.same
  obtain ⟨ps,h⟩ := tapeExists sb
  obtain ⟨qs,k,j⟩ := h.matching sb w r
  have left := g.sublist p s k
  have right := d.sublist q (l.raw.sol s) h
  by_cases hit : ∃ v ∈ rs, Between (Edge ps qs) P Q v ∧ m ≤ v.length
  · obtain ⟨_,v,e,n⟩ := hit
    exact .inl ⟨_,_,_,_,g,d,h,k,j,right,left,v,e,n⟩
  obtain ⟨f,e,o,c,u⟩ := reach right left j.edges.1
  have cap (t) (a : t ∈ rs) (b : f t = false) : t.length < m :=
    Nat.lt_of_not_ge (fun z => hit ⟨_,a,u _ b,z⟩)
  obtain ⟨_,_,x',a',d₁⟩ := cut g k p s c cap
  obtain ⟨_,_,y',b',d₂⟩ := cut d h q (l.raw.sol s) o cap
  rw [e] at b'
  exact .inr ⟨_,_,_,_,_,_,x',y',a',b',d₁,d₂,
    Start.matched closedEq l s x' y',Start.matched w r sb b' a'⟩

end RangeH.Marks.Clock.TwoEvent.History
