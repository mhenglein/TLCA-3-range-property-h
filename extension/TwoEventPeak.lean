import extension.TwoEventClimb

/- Peaks are necessary on one and the same source tape.
   The constants are fixed by the initial finite fork. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index
open Frontier Tm FixedOperator

variable {c : Aim} {P Q rs : List Word} {x y a b : L}
  {s l r z u v : Tm} {d K n k i j : Nat} {f g : Nat → Nat} {up : Bool}

def ceiling (P : List Word) := (P.map List.length).sum

theorem bounds {w : Word} (h : w ∈ P) : w.length ≤ ceiling P := by
  induction P with
  | nil => cases h
  | cons a b t =>
    rw [ceiling,List.map,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    have := t h
    unfold ceiling at this
    omega

theorem peaks (t : Match Eq x y) (p : Trip P x a) (q : Trip Q y b)
    (r : Approx b.raw a.raw) (v : Rich x) (w : Rich y)
    (bad : ¬ c.agrees x.raw y.raw a.raw b.raw) :
    ∃ K D, 2 ≤ K ∧ (∀ z ∈ P, z.length < D) ∧ (∀ z ∈ Q, z.length < D) ∧
      ∀ d, D ≤ d → ∀ k, Find c (Ratio K) P Q (Mountain P Q K d k) (levels d K k) x x.raw y.raw a.raw b.raw := by
  obtain ⟨m,j⟩ := finite a
  obtain ⟨n,i⟩ := finite b
  let K := m+n+2
  let D := ceiling P+ceiling Q+1
  have pos : 1 ≤ K := by unfold K; omega
  have l (z) (h : z ∈ P) : z.length < D := by have := bounds h; unfold D; omega
  have u (z) (h : z ∈ Q) : z.length < D := by have := bounds h; unfold D; omega
  have e := controlled (n := K) (forcedMatch r) (w.red q) (v.red p)
    (i.mono (by unfold K; omega)) (j.mono (by unfold K; omega))
  refine ⟨K,D,by unfold K; omega,l,u,?_⟩
  intro d a' k
  have m := Nat.le_trans a' (levels.high pos k)
  obtain ⟨_,_,_,_,f,g,h,o,a,b,d,s,k,x',visit,y'⟩ :=
    ordered (ratioClosed pos) t p q e bad (levels d K k)
      (fun z x => Nat.lt_of_le_of_lt (Operand.size _) (Nat.lt_of_lt_of_le (l z x) m))
      (fun z x => Nat.lt_of_le_of_lt (Operand.size _) (Nat.lt_of_lt_of_le (u z x) m))
  exact ⟨_,_,_,_,f,g,h,o,a,b,d,s,k,x',visit,mountains pos
    (fun z x => Nat.lt_of_lt_of_le (l z x) a') (fun z x => Nat.lt_of_lt_of_le (u z x) a') y'⟩

def Restriction (s l r : Tm) :=
  ∃ P Q a b K D, Trip P (name 0 s) a ∧ Trip Q (name 0 s) b ∧ a.raw = r ∧ b.raw = l ∧
    2 ≤ K ∧ (∀ z ∈ P, z.length < D) ∧ (∀ z ∈ Q, z.length < D) ∧
    ∀ d, D ≤ d → ∀ k, Find .interval (Ratio K) P Q (Mountain P Q K d k) (levels d K k) (name 0 s) s s r l

theorem fork (p : Red s r) (q : Red s l) (i : Approx l z) (j : Approx z r) (ne : ¬ H l z) :
    Restriction s l r := by
  obtain ⟨_,a,t,e⟩ := Trip.label p (name 0 s) (name.raw ..)
  obtain ⟨_,b,h,f⟩ := Trip.label q (name 0 s) (name.raw ..)
  have g : Approx b.raw a.raw := by rw [e,f]; exact approxTrans i j
  have k : ¬ Aim.interval.agrees (name 0 s).raw (name 0 s).raw a.raw b.raw := by
    rw [e,f]; exact fun t => ne (t z i j)
  obtain ⟨K,D,m,n,o,w⟩ := peaks (name.matching (.refl false s) 0) t h g
    (richName ..) (richName ..) k
  rw [name.raw,e,f] at w
  exact ⟨_,_,_,_,K,D,t,h,e,f,m,n,o,w⟩

theorem original {forward : Bool}
    (h : if forward then Turns 2 (ap D u) (ap D v) else Turns 2 (ap D v) (ap D u))
    (p : Red u l) (q : Red v r) (i : Approx l z) (j : Approx z r)
    (bad : ¬ H (ap D u) (ap D z)) :
    Restriction (if forward then ap D u else ap D v) (ap D l) (ap D r) := by
  have ne : ¬ H (ap D l) (ap D z) := fun e => bad (p.apR.eqH.trans e)
  have il : Approx (ap D l) (ap D z) := .app (.refl _ _) i
  have jr : Approx (ap D z) (ap D r) := .app (.refl _ _) j
  cases forward with
  | true => exact fork (h.red.trans q.apR) p.apR il jr ne
  | false => exact fork q.apR (h.red.trans p.apR) il jr ne

/-- Strictly increasing lengths towards a single common position.
    The boolean indicates the order of source occurrences. -/
inductive Stairs (rs : List Word) (up : Bool) : Nat → Nat → Nat → Prop where
  | stop {i j : Nat} : Order up i j → size rs i < size rs j → Stairs rs up 0 i j
  | more {i l j k : Nat} : Order up i l → size rs i < size rs l → Stairs rs up k l j →
      Stairs rs up (k+1) i j

theorem stairs (w : Ladder rs up n f g K d k i j) (a : size rs i < d)
    (b : levels d K k ≤ size rs j) : Stairs rs up k i j := by
  induction k generalizing d i with
  | zero => exact .stop w.1 (Nat.lt_of_lt_of_le a b)
  | succ k t =>
    obtain ⟨_,e,_,l,u,w⟩ := w
    exact .more e (Nat.lt_of_lt_of_le a l) (t w u b)

def RiseFall (rs : List Word) (k : Nat) :=
  ∃ i j l, j < rs.length ∧ l < rs.length ∧ Stairs rs true k i j ∧ Stairs rs false k l j

theorem Mountain.both (w : Mountain P Q K d k x y a b)
    (s : ∀ z ∈ P, z.length < d) (t : ∀ z ∈ Q, z.length < d) :
    ∃ rs, Tape x rs ∧ RiseFall rs k := by
  obtain ⟨rs,_,_,_,_,i,r,_,_,_,_,_,_,u,dir,_,_,e,h,_,_,x,y,g,q⟩ := w
  have v : levels d K k ≤ size rs i := Nat.le_trans u.2.1 (Operand.size _)
  have m := stairs g (s _ x) v
  have n := stairs q (t _ y) v
  cases dir
  · exact ⟨rs,r,_,_,_,u.1,e,n,m⟩
  exact ⟨rs,r,_,_,_,u.1,h,m,n⟩

end RangeH.Marks.Clock.TwoEvent.History.Index
