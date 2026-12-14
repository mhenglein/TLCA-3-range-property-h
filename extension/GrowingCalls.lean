import extension.UnusedTowers

/- A sequence of calls can grow indefinitely even in a class
   with no tie. At each new layer insert an application which
   uses its argument before erasing it, or one whose operator
   first takes a step. -/
namespace RangeH.Marks.Clock.Iteration
open Tm Frontier Guard RangeH.Marks.Thunk

def op (b : Bool) (t : Tm) :=
  if b then lam (ap (delay (wk t)) (v 0)) else ap (delay (delay t)) ident

def pad (c : Option Bool) (t : Tm) :=
  match c with
  | none => t
  | some b => ap (op b t) ident

def incBy (c : Option Bool) (t : Tm) := lam (pad c (ap (wk t) (v 0)))

def iter (c : Option Bool) : Nat → Tm
  | 0 => ident
  | n+1 => incBy c (iter c n)

def seed (c) := lam (lam (lam (ap (v 0)
  (ap (v 1) (ap (ap (ap (v 1) (v 2)) (v 2)) (incBy c (v 1)))))))
def dispatch (c) (a : Tm) := ap (ap a (seed c)) (seed c)
def call (c n) := ap (dispatch c (iter c (n-1))) (iter c n)
def row (c n) := ap (iter c n) (call c (n+1))
def out (c n) := lam (ap (v 0) (row c n))

variable {x y t : Tm} {k n i m : Nat} {b : Bool} {c : Option Bool}

theorem opRed (b t) : Red (op b t) (delay t) := by
  cases b with
  | true => exact (release (v 0) (wk t)).lam
  | false => exact release ident _

theorem unpad (c t) : Red (pad c t) t := by
  cases c with
  | none => exact .refl _
  | some b => exact (opRed b t).apL.trans (release _ _)

theorem seedRed (c) : Red (seed c) (seed none) :=
  (((Red.refl _).ap ((Red.refl _).ap ((Red.refl _).ap
    (unpad c (ap (wk (v 1)) (v 0))).lam))).lam).lam.lam

theorem iterClosed (c n) : Closed (iter c n) := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n i =>
    have h : Bdd 1 (wk (iter c n)) := i.mapRen (fun _ d => by omega)
    cases c with
    | none => exact ⟨h,Nat.zero_lt_succ _⟩
    | some b =>
      have e : Bdd 1 (ap (wk (iter (some b) n)) (v 0)) := ⟨h,Nat.zero_lt_succ _⟩
      have g := e.mapRen (r := Nat.succ) (m := 2) (fun _ d => by omega)
      have j := g.mapRen (r := Nat.succ) (m := 3) (fun _ d => by omega)
      have w : Bdd 1 (delay (delay (ap (wk (iter (some b) n)) (v 0)))) :=
        Bdd.mapRen (show Bdd 1 (delay (ap (wk (iter (some b) n)) (v 0))) from g) (fun _ d => by omega)
      cases b
      · exact ⟨⟨w,Nat.zero_lt_succ _⟩,Nat.zero_lt_succ _⟩
      exact ⟨⟨j,Nat.zero_lt_succ _⟩,Nat.zero_lt_succ _⟩

theorem seedClosed (c) : Closed (seed c) := by
  rcases c with _|(_|_) <;>
    simp [Closed,seed,incBy,pad,op,delay,wk,ident,ren,inc,Bdd]

theorem callClosed (c n) : Closed (call c n) :=
  ⟨⟨⟨iterClosed ..,seedClosed _⟩,seedClosed _⟩,iterClosed ..⟩

theorem rowClosed (c n) : Closed (row c n) := ⟨iterClosed ..,callClosed ..⟩

theorem subPad (c t s) : sub s (pad c t) = pad c (sub s t) := by
  cases c with
  | none => rfl
  | some b =>
    cases b <;> simp only [pad,op,sub,subDelay,sub_wk,Bool.false_eq_true,if_false,if_true] <;> rfl

theorem increment (c n x) :
    Turn (ap (iter c (n+1)) x) (pad c (ap (iter c n) x)) := by
  have h := Turn.beta (pad c (ap (wk (iter c n)) (v 0))) x
  unfold inst at h
  rw [subPad,sub,← inst,inst_wk] at h
  exact h

def width (b : Bool) : Nat := if b then 3 else 2

theorem expose (b t) : Turns (width b - 1) (pad (some b) t) t := by
  cases b with
  | true =>
    have h := Turn.beta (ap (delay (wk t)) (v 0)) ident
    unfold inst at h
    rw [sub,subDelay,← inst,inst_wk] at h
    exact .next h (.next (wrapTurn _ _) (.nil _))
  | false => exact .next (.more (wrapTurn _ _) (wrapTurn _ _)) (.nil _)

theorem thenTurns (h : Turns n x y) (d : Turns m y t) : Turns (m+n) x t := by
  induction h with
  | nil => exact d
  | next h _ i => exact .next h (i d)

theorem layer (b n t) :
    Turns (width b) (ap (iter (some b) (n+1)) t) (ap (iter (some b) n) t) := by
  have h := Turns.next (increment (some b) n t) (expose b _)
  rwa [show width b - 1 + 1 = width b by cases b <;> rfl] at h

theorem peel (l : i ≤ n) (b t) :
    Turns (i * width b) (ap (iter (some b) n) t) (ap (iter (some b) (n-i)) t) := by
  induction i generalizing n with
  | zero => rw [Nat.zero_mul]; exact .nil _
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_sub_succ,Nat.succ_mul]
      exact thenTurns (layer ..) (ih (by omega))

theorem done (b n t) :
    Turns (1 + n * width b) (ap (iter (some b) n) t) t := by
  have h := peel (Nat.le_refl n) b t
  rw [Nat.sub_self] at h
  exact thenTurns h (.next (.beta _ _) (.nil _))

theorem result (c n t) : ∃ i, Turns i (ap (iter c n) t) t := by
  cases c with
  | some b => exact ⟨_,done b n t⟩
  | none =>
    induction n with
    | zero => exact ⟨1,.next (.beta _ _) (.nil _)⟩
    | succ _ i =>
      obtain ⟨_,h⟩ := i
      exact ⟨_,.next (increment ..) h⟩

def frame (c) := lam (lam (ap (v 0) (ap (v 1)
  (ap (dispatch c (v 1)) (incBy c (v 1))))))

theorem openPair (c n) : Turn (dispatch c (iter c n)) (frame c) := by
  obtain ⟨_,h⟩ := result c n (seed c)
  apply h.operator.mpr
  cases c with
  | none => exact .beta _ _
  | some b => cases b <;> exact .beta _ _

theorem opens (c n) : Turn (call c n) (out c n) := by
  let a := iter c n
  let body := lam (ap (v 0) (ap (v 1) (ap (dispatch c (v 1)) (incBy c (v 1)))))
  have h := Turn.beta body a
  have r : wk a = a := (iterClosed ..).weak _
  have z : inst body a = out c n := by
    simp only [body,inst,dispatch,sub,(seedClosed _).fixed,incBy,subPad,sub_wk]
    simp only [up,push,r]
    change _ = lam (ap (v 0) (ap a (ap (dispatch c a) (incBy c a))))
    rw [incBy,r,dispatch]
  rw [z] at h
  exact .more (openPair c (n-1)) h

theorem finish (b n) :
    Complete (1+(1+n*width b)) (row (some b) n) (out (some b) (n+1)) :=
  ⟨thenTurns (done b n _) (.next (opens _ _) (.nil _)),by intro _ h; cases h⟩

theorem live (c n) : Sol (call c n) :=
  Sol.back (.under (.app (.var _ _))) (opens c n).red

theorem rowLive (b n) : Sol (row (some b) n) :=
  (live _ _).back (done b n _).red

theorem visit (h : Inside x (row (some b) n)) (l : n ≤ m) :
    Inside x (row (some b) m) := by
  induction l with
  | refl => exact h
  | step _ i => exact ((finish b _).1.inside i).under.right

theorem enters (b n) : Inside (call (some b) 0) (row (some b) n) :=
  visit ((Inside.refl _).next (opens _ 0)).under.right (Nat.zero_le n)

end RangeH.Marks.Clock.Iteration
