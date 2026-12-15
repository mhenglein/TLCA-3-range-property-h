import extension.TwoEventSigned

/- A finite-dimensional obstruction to shifting all the prices.
   Eliminate one coordinate from a strictly increasing chain of
   subspaces, working over integers with nonzero multiples. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Signed
open Frontier

def diff (r s : Int) (f g : Rate) : Rate := fun i => r * f i - s * g i
def times (r : Int) (f : Rate) : Rate := fun i => r * f i

variable {f g j k : Rate} {x y a b : L} {n : Nat} {r s : Int}

theorem diffuse (r s f g p) :
    amount (diff r s f g) p = r * amount f p - s * amount g p := by
  induction p with
  | nil => simp [amount]
  | cons i p h =>
    by_cases k : i < 4 <;> simp [amount,diff,k,Int.mul_add] at h ⊢ <;> omega

private theorem difference (r f g) : diff r 0 f g = times r f := by
  funext i
  simp [diff,times]

theorem scale (r f p) : amount (times r f) p = r * amount f p := by
  have h := diffuse r 0 f nil p
  simpa [difference] using h

theorem combine (u : Match (AtRate f g) x y) (v : Match (AtRate j k) x y) (r s) :
    Match (AtRate (diff r s f j) (diff r s g k)) x y := by
  have h {p q} (a : AtRate f g p q) (b : AtRate j k p q) :
      AtRate (diff r s f j) (diff r s g k) p q := by
    unfold AtRate at *
    rw [diffuse,diffuse,a,b]
  induction u with
  | erase l => exact .erase l
  | var _ c =>
    cases v with
    | erase l => exact .erase l
    | var _ d => exact .var _ (h c d)
  | abs c _ i =>
    cases v with
    | erase l => exact .erase l
    | abs d e => exact .abs (h c d) (i e)
  | app c _ _ i j =>
    cases v with
    | erase l => exact .erase l
    | app d e w => exact .app (h c d) (i e) (j w)

theorem multiply (u : Match (AtRate f g) x y) (r) :
    Match (AtRate (times r f) (times r g)) x y := by
  simpa [difference] using combine u u r 0

theorem Dies.unscale (d : Dies (times r f) x) (h : r ≠ 0) : Dies f x := by
  obtain ⟨_,_,p,l⟩ := d
  have aux {x y} (l : Match (AtRate (times r f) nil) x y) : Match (AtRate f nil) x y := by
    have m {p q} (a : AtRate (times r f) nil p q) : AtRate f nil p q := by
      simp [AtRate,scale] at a ⊢
      exact Classical.byContradiction fun d => Int.mul_ne_zero h d a
    induction l with
    | erase k => exact .erase k
    | var _ k => exact .var _ (m k)
    | abs k _ i => exact .abs (m k) i
    | app k _ _ i j => exact .app (m k) i j
  exact ⟨_,_,p,aux l⟩

theorem dormantZero (x) : Dormant nil x := by
  induction x with
  | v => exact .var _ rfl
  | lam _ _ i => exact .abs rfl i
  | ap _ _ _ i j => exact .app rfl i j

def Inside (A : List Nat) (f : Rate) := ∀ i, i ∉ A → f i = 0

def Stage (b a : L) : Nat → Rate → Prop
  | 0, f => f = nil
  | n+1, f => ∃ g, Stage b a n g ∧ Match (AtRate g f) b a

theorem zeroStage (l : Approx b.raw a.raw) (n) : Stage b a n nil := by
  induction n with
  | zero => rfl
  | succ _ i =>
    refine ⟨nil,i,?_⟩
    generalize h : b.raw = x at l
    generalize e : a.raw = y at l
    clear i
    induction l generalizing a b with
    | erase d => exact .erase (by rwa [h])
    | var => cases a <;> cases b <;> cases e <;> cases h; exact .var _ (by simp [AtRate])
    | abs _ i =>
      cases a <;> cases b <;> cases e <;> cases h
      exact .abs (by simp [AtRate]) (i rfl rfl)
    | app _ _ i j =>
      cases a <;> cases b <;> cases e <;> cases h
      exact .app (by simp [AtRate]) (i rfl rfl) (j rfl rfl)

theorem Stage.more (u : Stage b a n f) (l : Approx b.raw a.raw) : Stage b a (n+1) f := by
  induction n generalizing f with
  | zero =>
    rw [Stage] at u
    exact u ▸ zeroStage l 1
  | succ _ i =>
    obtain ⟨_,g,w⟩ := u
    exact ⟨_,i g,w⟩

theorem Stage.diff (u : Stage b a n f) (v : Stage b a n g) (r s) :
    Stage b a n (Signed.diff r s f g) := by
  induction n generalizing f g with
  | zero =>
    rw [Stage] at *
    subst_vars
    funext i
    simp [Signed.diff,nil]
  | succ _ i =>
    obtain ⟨_,w,k⟩ := u
    obtain ⟨_,m,e⟩ := v
    exact ⟨_,i w m,combine k e r s⟩

theorem width (l : Approx b.raw a.raw) (A : List Nat) (n w : Nat) (v : Nat → Rate)
    (live : ∀ i, i < n → Inside A (v i))
    (on : ∀ i, i < n → Stage b a (w+i+1) (v i))
    (off : ∀ i, i < n → ∀ r, r ≠ 0 → ¬ Stage b a (w+i) (times r (v i))) :
    n ≤ A.length := by
  induction n generalizing A w v with
  | zero => exact Nat.zero_le _
  | succ n step =>
    have ex : ∃ c, v 0 c ≠ 0 := by
      apply Classical.byContradiction
      intro d
      apply off 0 (by omega) 1 (by decide)
      have e : times 1 (v 0) = nil := by
        funext i
        have h : v 0 i = 0 := Classical.byContradiction fun h => d ⟨_,h⟩
        simp [times,nil,h]
      rw [e]; exact zeroStage l _
    obtain ⟨c,h⟩ := ex
    have mem : c ∈ A := Classical.byContradiction fun d => h (live 0 (by omega) _ d)
    let u := fun i => diff (v 0 c) (v (i+1) c) (v (i+1)) (v 0)
    have base i : Stage b a (w+1+i) (v 0) := by
      induction i with
      | zero => exact on 0 (by omega)
      | succ _ t => exact t.more l
    have aux : n ≤ (A.erase c).length := by
      apply step (A.erase c) (w+1) u
      · intro i j k d
        by_cases e : k = c
        · subst k
          simp [u,diff,Int.mul_comm]
        have g : k ∉ A := fun t => d ((List.mem_erase_of_ne e).mpr t)
        simp [u,diff,live _ (show i+1 < n+1 by omega) _ g,live 0 (by omega) _ g]
      · intro i j
        rw [show w+1+i = w+(i+1) by omega]
        exact (on _ (by omega)).diff (by rw [show w+(i+1)+1 = w+1+(i+1) by omega]; exact base _) _ _
      intro i j r k t
      apply off (i+1) (by omega) (r * v 0 c) (Int.mul_ne_zero k h)
      rw [show w+(i+1) = w+1+i by omega]
      have g := t.diff (base i) 1 (-(r * v (i+1) c))
      have e : diff 1 (-(r * v (i+1) c)) (times r (u i)) (v 0) =
          times (r * v 0 c) (v (i+1)) := by
        funext m
        simp [diff,times,u,Int.mul_sub,Int.neg_mul,Int.mul_assoc]
      rwa [e] at g
    have := List.length_erase_of_mem mem
    have := List.length_pos_of_mem mem
    omega

def Lift (b a : L) (v : Nat → Rate) (n : Nat) :=
  Match (AtRate nil (v 0)) b a ∧
  ∀ i, i < n → Match (AtRate (v i) (v (i+1))) b a

theorem Lift.on (h : Lift b a v n) (i) (j : i ≤ n) :
    Stage b a (i+1) (v i) := by
  induction i with
  | zero => exact ⟨nil,rfl,h.1⟩
  | succ i u => exact ⟨_,u (by omega),h.2 _ j⟩

private theorem eliminate {v} (e : Return x y a b) (h : Lift b a v n)
    (i) (j : i ≤ n) (r) (u : Stage b a i f) (d : Dies (diff r 1 (v i) f) y) :
    Dies (times r (v 0)) y := by
  induction i generalizing f with
  | zero =>
    rw [Stage] at u
    have z : diff r 1 (v 0) f = times r (v 0) := by
      funext i; simp [diff,u,times,nil]
    rwa [z] at d
  | succ i s =>
    obtain ⟨g,k,m⟩ := u
    exact s (by omega) k (transfer e (combine (h.2 _ j) m r 1) d)

theorem Lift.finite {v} (h : Lift b a v n) (e : Return x y a b) (A : List Nat)
    (w : A.length ≤ n) (u : ∀ i, i ≤ n → Inside A (v i)) : Dies (v 0) y := by
  apply Classical.byContradiction
  intro d
  have k : n+1 ≤ A.length := by
    refine width e.reverse A _ 0 v (fun i j => u i (by omega)) ?_ ?_
    · intro i j
      rw [Nat.zero_add]
      exact h.on i (by omega)
    intro i j r g t
    rw [Nat.zero_add] at t
    apply d
    apply Dies.unscale _ g
    apply eliminate e h i (by omega) r t
    have z : diff r 1 (v i) (times r (v i)) = nil := by
      funext k; simp [diff,times,nil]
    rw [z]
    exact ⟨[],_,.refl _,dormantZero _⟩
  omega

end RangeH.Marks.Clock.TwoEvent.History.Signed
