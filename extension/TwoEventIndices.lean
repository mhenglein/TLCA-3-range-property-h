import extension.TwoEventRoute

/- An occurrence of an event is indexed from the beginning of its
   actual root run. The map records every retained index, including
   repeated occurrences of one operator word. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index
open Frontier

def item : List Word → Nat → Word
  | [], _ => []
  | p::_, 0 => p
  | _::ps, i+1 => item ps i

def Before (rs : List Word) (i m : Nat) :=
  ∀ j, j < i → Operand.fuel (item rs j) < m

def AtCut (P : List Word) (x y : L) (i j m : Nat) :=
  ∃ u v, Start m i x u ∧ Start m j y v ∧ Divide P u v

structure Record (P : List Word) (x y : L) (rs ps : List Word) (f : Nat → Nat) : Prop where
  inc : ∀ ⦃i j⦄, i < j → j < ps.length → f i < f j
  range : ∀ ⦃i⦄, i < ps.length → f i < rs.length
  same : ∀ ⦃i⦄, i < ps.length → item ps i = item rs (f i)
  skipped : ∀ ⦃j⦄, j < rs.length → (∀ i, i < ps.length → f i ≠ j) → item rs j ∈ P
  cut : ∀ ⦃i m⦄, i < ps.length → Before rs (f i) m → AtCut P x y (f i) i m
  last : ∀ m, Before rs rs.length m → AtCut P x y rs.length ps.length m

variable {x y z v : L} {p q : Word} {rs ps qs P Q : List Word}
  {i j m : Nat} {f g : Nat → Nat}

private theorem tailSmall (e : Before (p::rs) (i+1) m) :
    Operand.fuel p < m ∧ Before rs i m :=
  ⟨e _ (Nat.zero_lt_succ _),fun _ a => e _ (Nat.succ_lt_succ a)⟩

private theorem skip (v : Record P z y rs ps f) (h : Pop x p z) (e : p ∈ P) :
    Record P x y (p::rs) ps (fun i => f i+1) := by
  have step {i j m} (l : Before (p::rs) (i+1) m) (k : Before rs i m → AtCut P z y i j m) :
      AtCut P x y (i+1) j m := by
    obtain ⟨a,b,r,s,w⟩ := k (tailSmall l).2
    exact ⟨a,b,.next h (tailSmall l).1 r,s,w⟩
  refine ⟨fun _ _ a b => Nat.succ_lt_succ (v.inc a b),
    fun _ a => Nat.succ_lt_succ (v.range a),fun _ a => v.same a,?_,
    fun _ _ j l => step l (v.cut j),fun _ l => step l (v.last _)⟩
  intro j b k
  cases j with
  | zero => exact e
  | succ j =>
    exact v.skipped (Nat.lt_of_succ_lt_succ b)
      (fun i a w => k _ a (congrArg Nat.succ w))

private def extend (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => f i+1

private theorem keep (t : Record P z v rs ps f) (a : Pop x p z) (b : Pop y p v)
    (d : Divide P x y) : Record P x y (p::rs) (p::ps) (extend f) := by
  have step {i j m} (l : Before (p::rs) (i+1) m) (k : Before rs i m → AtCut P z v i j m) :
      AtCut P x y (i+1) (j+1) m := by
    obtain ⟨u,v,r,s,w⟩ := k (tailSmall l).2
    exact ⟨u,v,.next a (tailSmall l).1 r,.next b (tailSmall l).1 s,w⟩
  refine ⟨?_,?_,?_,?_,?_,fun _ l => step l (t.last _)⟩
  · intro i j l r
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ i => exact Nat.succ_lt_succ (t.inc (by omega) (Nat.lt_of_succ_lt_succ r))
  · intro i l
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ => exact Nat.succ_lt_succ (t.range (Nat.lt_of_succ_lt_succ l))
  · intro i l
    cases i with
    | zero => rfl
    | succ => exact t.same (Nat.lt_of_succ_lt_succ l)
  · intro j l k
    cases j with
    | zero => exact (k 0 (Nat.zero_lt_succ _) rfl).elim
    | succ j =>
      exact t.skipped (Nat.lt_of_succ_lt_succ l)
        (fun i a w => k (i+1) (Nat.succ_lt_succ a) (congrArg Nat.succ w))
  · intro i m l k
    cases i with
    | zero => exact ⟨_,_,.nil _,.nil _,d⟩
    | succ i => exact step k (t.cut (Nat.lt_of_succ_lt_succ l))

theorem trace (a : Tape x rs) (b : Tape y ps) (r : Trip P x y) (s : Sol x.raw) :
    ∃ f, Record P x y rs ps f := by
  induction a generalizing y ps with
  | stop d =>
    cases b with
    | next v => exact (noTurn r.raw s d _ v.turn).elim
    | stop =>
      exact ⟨id,by
        refine ⟨?_,?_,?_,?_,?_,fun _ _ => ⟨_,_,.nil _,.nil _,r.finish s d⟩⟩ <;> simp⟩
  | next p _ i =>
    have h := s.fwd p.turn.red
    rcases r.projectEvent p with ⟨w,o⟩|⟨_,g,w,k⟩
    · obtain ⟨_,t⟩ := i b o h
      exact ⟨_,skip t p w⟩
    cases b with
    | stop d => exact (d _ g.turn).elim
    | next q j =>
      obtain ⟨rfl,rfl⟩ := g.unique q
      obtain ⟨_,t⟩ := i j w h
      exact ⟨_,keep t p g ⟨r,k⟩⟩

theorem pairAt {R} (p : Pairs R ps qs) (k : i < ps.length) :
    R (item ps i) (item qs i) := by
  induction p generalizing i with
  | nil => simp at k
  | next e _ j => cases i; exact e; exact j (Nat.lt_of_succ_lt_succ k)

end RangeH.Marks.Clock.TwoEvent.History.Index
