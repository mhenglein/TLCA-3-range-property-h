import extension.ClockDescent

/- Number the events of a complete run from zero. A reduction
   produces a strictly increasing map back to the events it kept.
   Record both the ranks and the separate reductions at these events. -/
namespace RangeH.Marks.Clock
open L

namespace Events

variable {n k m i j : Nat} {r s : Rank} {x y a b : L} {rs ps : List Rank}

open Classical in
noncomputable def event (x : L) : Rank × L :=
  if h : ∃ t : Rank × L, Pop x t.1 t.2 then h.choose else (zero,x)

noncomputable def state (x : L) : Nat → L
  | 0 => x
  | i+1 => state (event x).2 i

noncomputable def score (x : L) (i) := (event (state x i)).1

theorem fired (p : Pop x r y) : event x = (r,y) := by
  have h : ∃ t : Rank × L, Pop x t.1 t.2 := ⟨(r,y),p⟩
  have u := p.unique h.choose_spec
  rw [event,dif_pos h]
  exact Prod.ext u.1 u.2

theorem after (p : Pop x r y) (i) : state x (i+1) = state y i := by
  rw [state,fired p]

theorem here (p : Pop x r y) : score x 0 = r := by rw [score,state,fired p]

theorem later (p : Pop x r y) (i) : score x (i+1) = score y i := by rw [score,after p,score]

theorem stopped (h : Run x rs) : Stop (state x rs.length) := by
  induction h with
  | stop h => exact h
  | next p _ i => rw [List.length_cons,after p]; exact i

theorem get (h : Run x rs) (l : i < rs.length) :
    ∃ t, Pop (state x i) (score x i) t := by
  induction h generalizing i with
  | stop => cases l
  | next p _ ih =>
    cases i with
    | zero => rw [here p]; exact ⟨_,p⟩
    | succ => rw [after p,later p]; exact ih (Nat.lt_of_succ_lt_succ l)

theorem located (h : Run x rs) (le : i ≤ rs.length) : Red x.raw (state x i).raw := by
  induction i generalizing x rs with
  | zero => exact .refl _
  | succ i ih =>
    cases h with
    | stop => cases le
    | next p h =>
      rw [after p]
      exact p.red.trans (ih h (Nat.le_of_succ_le_succ le))

theorem compare {R} (k : Stable R) (l : Link R x y) (s : Sol x.raw)
    (h : Run x rs) (d : i ≤ rs.length) :
    Link R (state x i) (state y i) ∧ (i < rs.length → R (score x i) (score y i)) := by
  induction i generalizing x y rs with
  | zero =>
    refine ⟨l,fun t => ?_⟩
    cases h with
    | stop => cases t
    | next p =>
      obtain ⟨_,_,q,r,_⟩ := Link.pop k l s p
      rw [here p,here q]
      exact r
  | succ i ih =>
    cases h with
    | stop => cases d
    | next p h =>
      obtain ⟨_,_,q,_,v⟩ := Link.pop k l s p
      rw [after p,after q,later p,later q]
      have b := ih v (s.fwd p.red) h (Nat.le_of_succ_le_succ d)
      exact ⟨b.1,fun e => b.2 (Nat.lt_of_succ_lt_succ e)⟩

structure Kept (n k m : Nat) (x y : L) (f : Nat → Nat) : Prop where
  bound : ∀ i, i < m → f i < k
  mono : ∀ i j, i < j → j < m → f i < f j
  rank : ∀ i, i < m → score x (f i) = score y i
  split : ∀ i, i < m → Split n (state x (f i)) (state y i)
  all : ∀ i, i < k → n ≤ height (score x i) → ∃ j, j < m ∧ f j = i

theorem projection (h : Flow n x y) (u : Run x rs) (v : Run y ps) :
    ∃ f, Kept n rs.length ps.length x y f := by
  induction u generalizing y ps with
  | stop e =>
    cases (Run.stop (e.flow h)).unique v
    exact ⟨id,by constructor <;> intros <;> contradiction⟩
  | @next x a r rs p u ih =>
    rcases h.project p with ⟨c,g⟩|⟨b,q,g,s⟩
    · obtain ⟨f,w⟩ := ih g v
      refine ⟨fun i => f i + 1,fun i e => Nat.succ_lt_succ (w.bound i e),
        fun i j d e => Nat.succ_lt_succ (w.mono i j d e),?_,?_,?_⟩
      · intro i e
        rw [later p,w.rank i e]
      · intro i e
        rw [after p]
        exact w.split i e
      intro i e t
      cases i with
      | zero => rw [here p] at t; omega
      | succ i =>
        rw [later p] at t
        obtain ⟨j,d,rfl⟩ := w.all _ (Nat.lt_of_succ_lt_succ e) t
        exact ⟨j,d,rfl⟩
    cases v with
    | stop t => exact (t.noPop q).elim
    | next j v =>
      obtain ⟨rfl,rfl⟩ := j.unique q
      obtain ⟨f,w⟩ := ih g v
      let a : Nat → Nat := fun t => Nat.casesOn t 0 (fun i => f i + 1)
      refine ⟨a,?_,?_,?_,?_,?_⟩
      · intro i e
        cases i with
        | zero => exact Nat.zero_lt_succ _
        | succ i => exact Nat.succ_lt_succ (w.bound _ (Nat.lt_of_succ_lt_succ e))
      · intro i l t e
        cases l with
        | zero => cases t
        | succ l =>
          cases i with
          | zero => exact Nat.zero_lt_succ _
          | succ i =>
            exact Nat.succ_lt_succ (w.mono _ _ (Nat.lt_of_succ_lt_succ t)
              (Nat.lt_of_succ_lt_succ e))
      · intro i e
        cases i with
        | zero => exact (here p).trans (here j).symm
        | succ i =>
          change score _ (f i+1) = _
          rw [later p,later j]
          exact w.rank _ (Nat.lt_of_succ_lt_succ e)
      · intro i e
        cases i with
        | zero => exact ⟨h,s⟩
        | succ i =>
          change Split _ (state _ (f i+1)) _
          rw [after p,after j]
          exact w.split _ (Nat.lt_of_succ_lt_succ e)
      intro i e t
      cases i with
      | zero => exact ⟨0,Nat.zero_lt_succ _,rfl⟩
      | succ i =>
        rw [later p] at t
        obtain ⟨l,d,rfl⟩ := w.all _ (Nat.lt_of_succ_lt_succ e) t
        exact ⟨l+1,Nat.succ_lt_succ d,rfl⟩

end Events

end RangeH.Marks.Clock
