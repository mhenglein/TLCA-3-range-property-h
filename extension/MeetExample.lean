import extension.MeetShift

/- Four nested tests. Feeding the two partial applications back into
   the original input is essential to the disjunctive constraint. -/
namespace RangeH.Meets
open Tm Guard Code Frontier Spaced

abbrev delayI := pad 1

def leftArg (x : Tm) := two x bot ident
def rightArg (x : Tm) := two x delayI bot

def four {α : Type} (a b c d : α) (i : Fin 4) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def queries (x : Tm) : Fin 4 → Tm := four
  (two x ident (leftArg x)) (ap (two x (rightArg x) delayI) bot)
  (two x ident bot) (ap (two x bot delayI) bot)

def cells : List (Fin 4) := [0,1,2,3]

theorem hasCell : ∀ i, i ∈ cells := by decide

theorem eachCell (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem closedQueries {x} (hx : Closed x) (i) : Closed (queries x i) := by
  rcases eachCell i with rfl|rfl|rfl|rfl
  · exact twoClosed hx ci (twoClosed hx co ci)
  · exact ⟨twoClosed hx (twoClosed hx (padClosed 1) co) (padClosed 1),co⟩
  · exact twoClosed hx ci co
  · exact ⟨twoClosed hx co (padClosed 1),co⟩

theorem compileQueries (i) : C id (fun x => queries x i) := by
  have var := C.arg (id : Tm → Tm)
  have one := C.lit (u := (id : Tm → Tm)) ci
  have zero := C.lit (u := (id : Tm → Tm)) co
  have d := C.lit (u := (id : Tm → Tm)) (padClosed 1)
  rcases eachCell i with rfl|rfl|rfl|rfl
  · exact (var.app one).app ((var.app zero).app one)
  · exact ((var.app ((var.app d).app zero)).app d).app zero
  · exact (var.app one).app zero
  · exact ((var.app zero).app d).app zero

def tests (p : Trail) (x : Tm) := tuple cells (fun i => ap p.xi (queries x i))

theorem program (p : Trail) : C id (tests p) :=
  assemble (v := fun x i => ap p.xi (queries x i))
    (fun i => (C.lit p.closedXi).app (compileQueries i)) cells

def outputAt (p : Trail) (x : Tm) (i : Fin 4) := Yes p (queries x i)

theorem monoYes {p : Trail} (hp : p.Complete) {x y} (hy : Closed y)
    (l : Below x y) (a : Yes p x) : Yes p y := by
  rcases p.exhaustive hp hy with h|h
  · exact h
  · exact (strict p (.trans (.eq a.symm) (.trans (.app (.refl _) l) (.eq h)))).elim

/-- The two smaller tests imply the respective larger tests. -/
theorem lowerTests {p : Trail} (c : p.Complete) {x} (hx : Closed x) :
    (outputAt p x 2 → outputAt p x 0) ∧ (outputAt p x 3 → outputAt p x 1) := by
  constructor
  · exact monoYes c (closedQueries hx 0)
      (.app (.refl _) (.least _))
  · exact monoYes c (closedQueries hx 1)
      (.app (.app (.app (.refl _) (.least _)) (.refl _)) (.refl _))

theorem jointBottom {x a b} (u : Sol (two x bot a)) (v : Sol (two x b bot)) :
    Sol (two x bot bot) := by
  have j : Joint (two x bot a) (two x b bot) (two x bot bot) :=
    .app (.app (.same x) (.left not_sol_bot)) (.right not_sol_bot)
  exact j.run .nil u v

variable {e : Listing} (w : Machine e)

/-- With A and B positive, one of the feedback arguments must be
    unsolvable. It can be replaced by bottom in H. -/
theorem forced {x} (hx : Closed x) (a : outputAt w.trail x 0)
    (b : outputAt w.trail x 1) : outputAt w.trail x 2 ∨ outputAt w.trail x 3 := by
  have u := twoStrict w hx ci (twoClosed hx co ci)
    (twoClosed hx (padClosed 1) co) (padClosed 1) a b
  by_cases l : Sol (leftArg x)
  · have dead : ¬ Sol (rightArg x) := fun h => u (jointBottom l h)
    right
    exact H.trans (.app (.refl _) (.app (.app (.app (.refl _) (H.toBot dead).symm)
      (.refl _)) (.refl _))) b
  · left
    exact H.trans (.app (.refl _) (.app (.refl _) (H.toBot l).symm)) a

theorem incompatible {x} (hx : Closed x) (a : outputAt w.trail x 2)
    (b : outputAt w.trail x 3) : False := by
  have u := twoStrict w hx ci co co (padClosed 1) a b
  have l : Sol (two x ident bot) := (survives w.complete (closedQueries hx 2)).mp a 0
  have r : Sol (ap (two x bot delayI) bot) := (survives w.complete (closedQueries hx 3)).mp b 0
  exact u (jointBottom r.left l)


/-! ## Exhaustion and the seven witnesses -/

def row (i : Fin 7) : Fin 4 → Bool :=
  match i.val with
  | 0 => four false false false false
  | 1 => four true  false false false
  | 2 => four false true  false false
  | 3 => four true  false true  false
  | 4 => four false true  false true
  | 5 => four true  true  true  false
  | _ => four true  true  false true

def marked (i : Fin 7) (j : Fin 4) : Prop := row i j = true

theorem listed : ∀ a b c d : Bool, (c = true → a = true) → (d = true → b = true) →
    (a = true → b = true → c = true ∨ d = true) → (c = true → d = true → False) →
    ∃ i : Fin 7, ∀ j : Fin 4, four a b c d j = row i j := by decide

theorem exhaust {x} (hx : Closed x) :
    ∃ i, ∀ j, outputAt w.trail x j ↔ marked i j := by
  classical
  let f := outputAt w.trail x
  have l := lowerTests w.complete hx
  obtain ⟨i,h⟩ := listed (decide (f 0)) (decide (f 1)) (decide (f 2)) (decide (f 3))
    (by simpa only [decide_eq_true_eq] using l.1)
    (by simpa only [decide_eq_true_eq] using l.2)
    (by simpa only [decide_eq_true_eq] using forced w hx)
    (by simpa only [decide_eq_true_eq] using incompatible w hx)
  refine ⟨i,fun j => ?_⟩
  unfold marked
  rw [← h j]
  rcases eachCell j with rfl|rfl|rfl|rfl <;> exact (decide_eq_true_iff).symm

def input (i : Fin 7) : Tm :=
  match i.val with
  | 0 => bot
  | 1 => lam (lam (ap (v 0) ident))
  | 2 => lam (lam (ap (v 1) delayI))
  | 3 => lam (lam (ap (v 1) ident))
  | 4 => lam (lam (ap (ap (v 0) bot) delayI))
  | 5 => pick false
  | _ => pick true

theorem eachRow (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega

theorem inputClosed (i) : Closed (input i) := by
  rcases eachRow i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact co
  · exact ⟨Nat.zero_lt_succ 1,embed ci 2⟩
  · exact ⟨Nat.lt_succ_self 1,embed (padClosed 1) 2⟩
  · exact ⟨Nat.lt_succ_self 1,embed ci 2⟩
  · exact ⟨⟨Nat.zero_lt_succ 1,embed co 2⟩,embed (padClosed 1) 2⟩
  · exact pickClosed false
  · exact pickClosed true

/-- A finite certificate for the displayed inputs only. The search
    used by the classifier itself has no fuel bound. -/
def deadHead : Tm → Bool
  | ap f a => decide (ap f a = bot) || deadHead f
  | _ => false

theorem deadHeadSound {x} (h : deadHead x = true) : H x bot := by
  induction x with
  | v => contradiction
  | lam => contradiction
  | ap f a ih _ =>
    simp only [deadHead,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h|h
    · rw [h]; exact .refl _
    · exact (H.app (ih h) (.refl _)).trans (H.botApp _)

def checked (x : Tm) (answer : Bool) : Bool :=
  let y := passes 6 x
  if answer then decide (y = ident) else decide (y = delayI) || deadHead y

theorem witnessReductions : ∀ i : Fin 7, ∀ j : Fin 4,
    checked (queries (input i) j) (row i j) = true := by decide

theorem checkedSound {x answer} (h : checked x answer = true) :
    Yes w.trail x ↔ answer = true := by
  have r := (passesRed x 6).eqH
  cases answer with
  | true =>
    simp only [checked,↓reduceIte,decide_eq_true_eq] at h
    rw [h] at r
    exact iff_of_true (H.app (.refl _) r) rfl
  | false =>
    simp only [checked,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,decide_eq_true_eq] at h
    refine iff_of_false ?_ (by decide)
    intro y
    have good : Yes w.trail (passes 6 x) := (H.app (.refl _) r.symm).trans y
    rcases h with h|h
    · rw [h] at good
      exact exclusive w _ (padClosed 1) good (H.app (.refl _) (padApp 0 bot))
    · exact w.trail.distinct (good.symm.trans (.app (.refl _) (deadHeadSound h)))

theorem hit (i j) : outputAt w.trail (input i) j ↔ marked i j :=
  checkedSound w (witnessReductions i j)

end RangeH.Meets
