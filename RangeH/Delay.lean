import RangeH.Head

namespace RangeH

open Tm

/- A head-evaluation derivation with its exact number of evaluator
   transitions.  The constructors corresponding to `app`, `pop`, and
   `under` each consume one unit. -/
inductive EvalN : Tm → List Tm → Nat → Prop where
  | var (i : Nat) (xs : List Tm) : EvalN (v i) xs 0
  | app {f a : Tm} {xs : List Tm} {n : Nat} :
      EvalN f (a :: xs) n → EvalN (ap f a) xs (n + 1)
  | pop {b a : Tm} {xs : List Tm} {n : Nat} :
      EvalN (inst b a) xs n → EvalN (lam b) (a :: xs) (n + 1)
  | under {b : Tm} {n : Nat} :
      EvalN b [] n → EvalN (lam b) [] (n + 1)

theorem Eval.toN {t : Tm} {xs : List Tm} (h : Eval t xs) :
    ∃ n, EvalN t xs n := by
  induction h with
  | var i xs => exact ⟨0, .var i xs⟩
  | app h ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .app hn⟩
  | pop h ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .pop hn⟩
  | under h ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .under hn⟩

theorem Stack.refl : ∀ xs : List Tm, Stack Par xs xs
  | [] => .nil
  | x :: xs => .cons (Par.refl x) (Stack.refl xs)

/- Parallel reduction cannot increase the exact head-evaluation cost.  The
   stack relation lets the argument at each application change in parallel.
   In the beta case the source `.app` and `.pop` are skipped together. -/
theorem EvalN.parStack {a b : Tm} {xs ys : List Tm} {n : Nat}
    (h : EvalN a xs n) (p : Par a b) (q : Stack Par xs ys) :
    ∃ m, m ≤ n ∧ EvalN b ys m := by
  induction h generalizing b ys with
  | var i xs =>
      cases p
      exact ⟨0, Nat.zero_le _, .var i ys⟩
  | @app f a xs n h ih =>
      cases p with
      | ap pf px =>
          obtain ⟨m, hm, h'⟩ := ih pf (.cons px q)
          exact ⟨m + 1, Nat.succ_le_succ hm, .app h'⟩
      | beta hb hx =>
          cases h with
          | pop hbody =>
              obtain ⟨m, hm, h'⟩ := ih (Par.lam hb) (.cons hx q)
              cases h' with
              | pop htarget =>
                  exact ⟨_, by omega, htarget⟩
  | @pop b a xs n h ih =>
      cases p with
      | lam hb =>
          cases q with
          | cons qx qxs =>
              have hp : Par (inst b a) (inst _ _) :=
                Par.mapSub hb (s := push a v) (r := push _ v) (by
                  intro i
                  cases i with
                  | zero => exact qx
                  | succ i => exact Par.var i)
              obtain ⟨m, hm, h'⟩ := ih hp qxs
              exact ⟨m + 1, Nat.succ_le_succ hm, .pop h'⟩
  | @under b n h ih =>
      cases p with
      | lam hb =>
          cases q
          obtain ⟨m, hm, h'⟩ := ih hb .nil
          exact ⟨m + 1, Nat.succ_le_succ hm, .under h'⟩

theorem EvalN.red {a b : Tm} {xs : List Tm} {n : Nat}
    (h : EvalN a xs n) (r : Red a b) :
    ∃ m, m ≤ n ∧ EvalN b xs m := by
  induction r generalizing n with
  | refl => exact ⟨n, Nat.le_refl _, h⟩
  | @step a b c p r ih =>
      obtain ⟨m, hm, h'⟩ := h.parStack p (Stack.refl xs)
      obtain ⟨k, hk, h''⟩ := ih h'
      exact ⟨k, Nat.le_trans hk hm, h''⟩

/- The application spine adds exactly one transition per stack argument. -/
theorem EvalN.spine_iff (t : Tm) (xs : List Tm) (n : Nat) :
    EvalN (spine t xs) [] n ↔
      ∃ k, EvalN t xs k ∧ n = k + xs.length := by
  induction xs generalizing t n with
  | nil =>
      simp
  | cons x xs ih =>
      constructor
      · intro h
        obtain ⟨m, hm, hlen⟩ := (ih (t := ap t x) (n := n)).mp h
        cases hm with
        | app h' =>
            refine ⟨_, h', ?_⟩
            simp only [List.length_cons] at *
            omega
      · rintro ⟨k, h, hlen⟩
        have hsp : EvalN (spine (ap t x) xs) [] (k + 1 + xs.length) :=
          (ih (t := ap t x) (n := k + 1 + xs.length)).mpr
            ⟨k + 1, EvalN.app h, rfl⟩
        subst n
        simpa [spine, List.foldl, List.length_cons, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm] using hsp

theorem EvalN.spineEval {t : Tm} {xs : List Tm} {n : Nat}
    (h : EvalN t xs n) : EvalN (spine t xs) [] (n + xs.length) :=
  (EvalN.spine_iff t xs (n + xs.length)).mpr ⟨n, h, rfl⟩

theorem EvalN.root {b x : Tm} {xs : List Tm} {n : Nat}
    (h : EvalN (spine (ap (lam b) x) xs) [] n) :
    ∃ k, EvalN (spine (inst b x) xs) [] k ∧ n = k + 2 := by
  obtain ⟨m, hm, hlen⟩ := (EvalN.spine_iff (ap (lam b) x) xs n).mp h
  cases hm with
  | app hlam =>
      cases hlam with
      | pop hbody =>
          have htarget := EvalN.spineEval hbody
          refine ⟨_, htarget, ?_⟩
          omega

theorem endless {α : Type} (P : α → Prop) (f : α → Tm) (g : α → α)
    (hs : ∀ i, P i → P (g i))
    (r : ∀ i, P i → ∃ b x xs,
      f i = spine (ap (lam b) x) xs ∧
        Red (spine (inst b x) xs) (f (g i)))
    (i : α) (p : P i) : ¬ Sol (f i) := by
  have noEval : ∀ n, ∀ j, P j → EvalN (f j) [] n → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro j pj hj
        obtain ⟨b, x, xs, hshape, hnext⟩ := r j pj
        rw [hshape] at hj
        obtain ⟨k, hk, hdrop⟩ := EvalN.root hj
        obtain ⟨m, hm, htarget⟩ := EvalN.red hk hnext
        have hlt : m < n := by omega
        exact ih m hlt (g j) (hs j pj) htarget
  intro h
  obtain ⟨n, hn⟩ := h.toN
  exact noEval n i p hn

end RangeH
