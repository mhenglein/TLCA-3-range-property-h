import extension.NoLattice

/- Two applications of the spaced classifier with a one-place offset.
   Unlike exclusive, the two terms may use different initial arguments. -/

namespace RangeH.Meets
open Tm Guard Code Frontier Spaced

/-- Aligned arguments. At every position at least one side is bottom. -/
inductive Gaps : List Tm → List Tm → Prop where
  | nil : Gaps [] []
  | cons {a b l r} : (a = bot ∨ b = bot) → Gaps l r → Gaps (a::l) (b::r)

theorem Gaps.snoc {l r} (g : Gaps l r) {a b} (h : a = bot ∨ b = bot) :
    Gaps (l ++ [a]) (r ++ [b]) := by
  induction g with
  | nil => exact .cons h .nil
  | cons e _ ih => exact .cons e ih

theorem spineSnoc (x l a) : spine x (l ++ [a]) = ap (spine x l) a := by
  simp only [spine,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem spineBots (x l n) :
    spine x (l ++ List.replicate n bot) = many bot n (spine x l) := by
  have aux (x) (n) : spine x (List.replicate n bot) = many bot n x := by
    induction n generalizing x with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,spine_cons,many,ih]
  rw [show spine x (l ++ List.replicate n bot) =
    spine (spine x l) (List.replicate n bot) by simp only [spine,List.foldl_append]]
  exact aux _ _

theorem Gaps.bots {l r} (g : Gaps l r) (k) :
    Gaps (l ++ List.replicate k bot) (r ++ List.replicate k bot) := by
  induction g with
  | nil =>
    simp only [List.nil_append]
    induction k with
    | zero => exact .nil
    | succ _ ih => rw [List.replicate_succ]; exact .cons (.inl rfl) ih
  | cons e _ ih => exact .cons e ih

/-- On the right the extra bottom is at the end after every whole block. -/
def Aligned (n : Nat) (f : Tm → Tm) : Prop :=
  ∃ l r, n ≤ l.length ∧ Gaps l r ∧
    (∀ x, f x = spine x l) ∧ (∀ x, f (ap x bot) = ap (spine x r) bot)

theorem Aligned.next {f n} (e : Aligned n f) (k) :
    Aligned (n+1) (fun x => half (k+1) (f x)) := by
  obtain ⟨l,r,hl,g,a,b⟩ := e
  let t := pad (k+1)
  refine ⟨((l ++ [t]) ++ [bot]) ++ List.replicate k bot,
          ((r ++ [bot]) ++ [t]) ++ List.replicate k bot,?_,
          ((g.snoc (.inr rfl)).snoc (.inl rfl)).bots k,?_,?_⟩
  · simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  · intro x
    dsimp only
    rw [half,a,spineBots,spineSnoc,spineSnoc]
    rfl
  · intro x
    dsimp only
    rw [half,b,spineBots,spineSnoc,spineSnoc,manySnoc bot k]

theorem Aligned.probe {f n} (e : Aligned n f) (k) :
    Aligned (n+1) (fun x => Spaced.probe k (f x)) := by
  obtain ⟨l,r,h,z⟩ := (e.next k).next k
  exact ⟨l,r,by omega,z⟩

open Machine in
theorem aligned (e : Listing) (n) :
    Aligned n (fun x => inst (atDepth e n).tape x) := by
  induction n with
  | zero => exact ⟨[],[],Nat.le_refl _,.nil,fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    rcases move e n with ⟨_,_,h⟩ | ⟨_,_,k,_,h⟩
    · rw [h]; simp only [lowInst]; exact ih.probe 0
    · rw [h]; simp only [highInst]; exact ih.probe k

/-- A positive pair must survive arbitrarily long aligned sequences. -/
theorem longRuns {e : Listing} (w : Machine e) {a b}
    (ha : Closed a) (hb : Closed b)
    (ya : Yes w.trail a) (yb : Yes w.trail (ap b bot)) (n) :
    ∃ l r, n ≤ l.length ∧ Gaps l r ∧ Sol (spine a l) ∧ Sol (spine b r) := by
  obtain ⟨l,r,h,g,al,br⟩ := aligned e n
  have x := (w.carryEq a n).sol ((survives w.complete ha).mp ya n)
  have y := (w.carryEq (ap b bot) n).sol
    ((survives w.complete (show Closed (ap b bot) from ⟨hb,co⟩)).mp yb n)
  dsimp only at al br
  rw [al] at x
  rw [br] at y
  exact ⟨l,r,h,g,x,y.left⟩


/-! ## The head variable must be supplied by the fixed prefix -/

theorem solStart {x l} (h : Sol (spine x l)) : Sol x := by
  induction l generalizing x with
  | nil => exact h
  | cons _ _ ih => exact (ih h).left

theorem solStack {x y} (h : H x y) (l) (s : Sol (spine x l)) : Sol (spine y l) := by
  induction l generalizing x y with
  | nil => exact h.sol s
  | cons a _ ih => exact ih (H.app h (.refl a)) s

def Missing (s t u : Env) := ∀ i, ¬ Sol (s i) ∨ ¬ Sol (t i) ∨ ¬ Sol (u i)

theorem neutralClash {x} (h : Neutral x) {s t u} (m : Missing s t u)
    (a : Sol (sub s x)) (b : Sol (sub t x)) (c : Sol (sub u x)) : False := by
  induction h with
  | var i => exact ((m i).resolve_left (fun f => f a)).elim (fun f => f b) (fun f => f c)
  | app _ ih => exact ih a.left b.left c.left

/-- Three evaluations of the same head form. The third has no arguments.
    Free variables are absent from at least one environment. Each binder
    receives bottom on at least one of the first two stacks. -/
theorem headClash {x} (h : Hnf x) {s t u} (m : Missing s t u)
    {l r} (g : Gaps l r) (k : weight x ≤ l.length)
    (a : Sol (spine (sub s x) l)) (b : Sol (spine (sub t x) r))
    (c : Sol (sub u x)) : False := by
  induction h generalizing l r s t u with
  | neu h => exact neutralClash h m (solStart a) (solStart b) c
  | @abs x _ ih =>
    cases g with
    | nil => simp [weight] at k
    | @cons y z l r e g =>
      have ma : Missing (push y s) (push z t) (up u) := by
        intro i
        cases i with
        | zero =>
          rcases e with rfl|rfl
          · exact .inl not_sol_bot
          · exact .inr (.inl not_sol_bot)
        | succ i =>
          exact (m i).imp_right (fun d => d.imp_right
            (fun h v => h (Sol.pullRen v)))
      have p := H.beta (sub (up s) x) y
      have q := H.beta (sub (up t) x) z
      rw [inst_up] at p q
      cases c with
      | under c =>
        exact ih ma g (by simpa [weight] using k) (solStack p l a) (solStack q r b) c

/-- If both shifted tests pass, the open input must demand a free
    variable. Replacing all of them by bottom makes it unsolvable. -/
theorem strictPrefix {e : Listing} (w : Machine e) {z : Tm} (s t : Env)
    (hs : Closed (sub s z)) (ht : Closed (sub t z))
    (a : Yes w.trail (sub s z)) (b : Yes w.trail (ap (sub t z) bot)) :
    ¬ Sol (sub (fun _ => bot) z) := by
  intro c
  obtain ⟨u,d,h⟩ := sol_iff_hnf.mp (Sol.pull c)
  obtain ⟨l,r,k,g,pa,pb⟩ := longRuns w hs ht a b (weight u)
  exact headClash h (s := s) (t := t) (u := fun _ => bot)
    (fun _ => .inr (.inr not_sol_bot)) g k
    (solStack (d.eqH.uniform s) l pa) (solStack (d.eqH.uniform t) r pb)
    ((d.eqH.uniform _).sol c)

def two (x y z : Tm) := ap (ap x y) z

theorem twoClosed {x y z} (a : Closed x) (b : Closed y) (c : Closed z) :
    Closed (two x y z) := ⟨⟨a,b⟩,c⟩

theorem twoStrict {e : Listing} (w : Machine e) {x a b c d}
    (hx : Closed x) (ha : Closed a) (hb : Closed b) (hc : Closed c) (hd : Closed d)
    (l : Yes w.trail (two x a b)) (r : Yes w.trail (ap (two x c d) bot)) :
    ¬ Sol (two x bot bot) := by
  have inst2 (s) : sub s (two x (v 0) (v 1)) = two x (s 0) (s 1) := by
    simp only [two,sub,hx.fixed]
  have h := strictPrefix w (z := two x (v 0) (v 1)) (push a (push b v)) (push c (push d v))
  simp only [inst2] at h
  exact h (twoClosed hx ha hb) (twoClosed hx hc hd) l r

end RangeH.Meets
