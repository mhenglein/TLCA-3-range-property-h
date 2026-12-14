import extension.ForkRuns

/- Strictness persists at the selected descendant. Each subsequent
   selection can therefore exceed the preceding complete run. -/
namespace RangeH.Marks.Clock
open Frontier

variable {x y : Tm} {n k : Nat}

theorem OrderedRun.length {p s} (h : OrderedRun k x p s) (e : Complete n x y) : k < n := by
  have before (i) (l : i ≤ k) : p i < n := by
    obtain ⟨d,_,u⟩ := h.source i l
    have aux {a b c d : Tm} {r m} (e : Complete m a b) (f : Turns r a c) (g : Turn c d) :
        r < m := by
      obtain ⟨w,t⟩ := e
      induction f generalizing m with
      | nil =>
        cases w with
        | nil => exact (t _ g).elim
        | next => exact Nat.zero_lt_succ _
      | next z _ ih =>
        cases w with
        | nil => exact (t _ z).elim
        | next l w =>
          cases z.unique l
          exact Nat.succ_lt_succ (ih g w)
    exact aux e d u
  obtain ⟨side,g⟩ := h.order
  cases side with
  | true =>
    have le (i) (a : i ≤ k) : i ≤ p i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have u : p i < p (i+1) := g i _ (Nat.lt_succ_self _) a
        exact Nat.lt_of_le_of_lt (ih (by omega)) u
    exact Nat.lt_of_le_of_lt (le k (Nat.le_refl _)) (before k (Nat.le_refl _))
  | false =>
    have le (i) (a : i ≤ k) : i + p i ≤ p 0 := by
      induction i with
      | zero => omega
      | succ i ih =>
        have u : p (i+1) < p i := g i _ (Nat.lt_succ_self _) a
        have z := ih (by omega)
        omega
    have := le k (Nat.le_refl _)
    have := before 0 (Nat.zero_le _)
    omega

/-- One nested sequence, with each new selection longer than the
    entire preceding run. Continue from its endpoint. -/
theorem Tied.nested (h : Tied x) (margin : Nat → Nat) :
    ∃ f : Nat → Tm, f 0 = x ∧ (∀ i, Tied (f i)) ∧
      ∀ i, ∃ n m u v p s, Complete n (f i) u ∧ Inside u (f (i+1)) ∧ Complete m (f (i+1)) v ∧
          n + margin i + 1 < m ∧ ProperRun (n + margin i + 1) (f (i+1)) p s := by
  let D := {t : Tm // Tied t}
  have step (i : Nat) (t : D) :
      ∃ a : D, ∃ n m u v p s, Complete n t.val u ∧ Inside u a.val ∧ Complete m a.val v ∧
          n + margin i + 1 < m ∧ ProperRun (n + margin i + 1) a.val p s := by
    obtain ⟨n,_,w⟩ := completeExists t.property.live
    obtain ⟨a,_,_,z,j,r⟩ := (t.property.congr w.1.red.eqH).next (n + margin i)
    obtain ⟨_,_,e⟩ := completeExists j.live
    exact ⟨⟨a,j⟩,_,_,_,_,_,_,w,z,e,r.1.length e,r⟩
  let f (i) := Nat.rec (motive := fun _ => D) ⟨x,h⟩ (fun j t => (step j t).choose) i
  exact ⟨fun i => (f i).val,rfl,fun i => (f i).property,fun i => (step i (f i)).choose_spec⟩


def Pair (x y : Tm) := Approx x y ∧ Below y x ∧ ¬ H x y

theorem Pair.live (h : Pair x y) : Sol x :=
  Tied.live ⟨y,Directed.below ⟨_,_,.refl _,.refl _,h.1⟩,h.2⟩

theorem Pair.finish (h : Pair x y) : ∃ n u v, Complete n x u ∧ Complete n y v ∧ Pair u v := by
  obtain ⟨_,_,f⟩ := completeExists h.live
  obtain ⟨_,g,w,_⟩ := f.matching h.1 h.live
  have b := (Below.congr g.1.red.eqH f.1.red.eqH).mp h.2.1
  exact ⟨_,_,_,f,g,w,b,fun e => h.2.2 (f.1.red.eqH.trans (e.trans g.1.red.eqH.symm))⟩

def Segment (d : Nat) (x y a b : Tm) :=
  ∃ n u v p s t, Complete n x u ∧ Complete n y v ∧ Inside u a ∧ Inside v b ∧
    Sequence (n+d+1) a b p s t ∧ ProperRun (n+d+1) a p s ∧ ProperRun (n+d+1) b p t

/-- After a single initial choice of comparable reducts we can
    visit complete runs on both sides before each new selection. -/
theorem Pair.nested (h : Pair x y) (margin : Nat → Nat) :
    ∃ f g : Nat → Tm, f 0 = x ∧ g 0 = y ∧ (∀ i, Pair (f i) (g i)) ∧
      ∀ i, Segment (margin i) (f i) (g i) (f (i+1)) (g (i+1)) := by
  let D := {t : Tm × Tm // Pair t.1 t.2}
  have step (i : Nat) (t : D) :
      ∃ a : D, Segment (margin i) t.val.1 t.val.2 a.val.1 a.val.2 := by
    obtain ⟨n,_,_,e,g,l,r,z⟩ := t.property.finish
    obtain ⟨a,b,_,_,_,i,j,w,r',z',_,s⟩ := strictSequences l r z (n + margin i)
    exact ⟨⟨(a,b),w,r',z'⟩,_,_,_,_,_,_,e,g,i,j,s⟩
  let f (i) := Nat.rec (motive := fun _ => D) ⟨(x,y),h⟩ (fun j t => (step j t).choose) i
  exact ⟨fun i => (f i).val.1,fun i => (f i).val.2,rfl,rfl,fun i => (f i).property,
    fun i => (step i (f i)).choose_spec⟩

end RangeH.Marks.Clock
