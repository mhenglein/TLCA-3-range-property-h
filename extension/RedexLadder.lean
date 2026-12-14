import extension.RedexOrigin

/- A path of any prescribed positive length can be necessary for a
   fixed fork, even when a single complete pass identifies the ends. -/
namespace RangeH.Marks.Clock
namespace Colour

theorem Step.refl {α} (P : α → Prop) (x : Tree α) : Step P x x := by
  induction x with
  | var => exact .var _
  | abs _ i => exact .abs i
  | app _ _ i j => exact .app i j
  | old _ _ _ i j => exact .keep i j

namespace Ladder
open RangeH.Marks.Clock.Colour.Tree Frontier

abbrev node := Tree Nat
def one : node := abs (var 0)
def omegaTerm (n : Nat) : node :=
  old n (app (var 0) (var 0)) (abs (app (var 0) (var 0)))

def nest (i : Nat) : Nat → node
  | 0 => one
  | n+1 => old i (nest (i+1) n) one

def source (n) := old 0 (nest 1 (n+1)) (omegaTerm (n+2))
def lower (n) := old 0 (nest 1 n) (omegaTerm (n+2))
def upper (n) := nest 1 (n+1)
def next (i j : Nat) := j = i + 1

private theorem initial (i n) : Initial (nest i n) := by
  induction n generalizing i with
  | zero => trivial
  | succ _ ih => exact ⟨ih _,trivial⟩

private theorem nestSubst (i n s) : subst s (nest i n) = nest i n := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [nest,subst,ih]
    rfl

private theorem last (i n) :
    Step (· = i+n) (nest i (n+1)) (nest i n) := by
  induction n generalizing i with
  | zero =>
    exact Step.fire (ok := (· = i+0)) (b := one) (a := one) (k := i) rfl
      (.refl _ _) (.refl _ _)
  | succ n ih =>
    rw [show i+(n+1) = i+1+n by omega]
    exact .keep (ih _) (.refl _ _)

/-- Two distinct nested redexes, one contracted on each side. The last argument of the
    lower endpoint is unsolvable and that of the upper is I. -/
theorem fork (n) :
    Initial (source n) ∧ Step (· = 0) (source n) (upper n) ∧
      Step (· = n+1) (source n) (lower n) := by
  refine ⟨⟨initial _ _,by simp [omegaTerm,Initial,Fresh]⟩,?_,?_⟩
  · have e : insert (upper n) (omegaTerm (n+2)) = upper n := nestSubst ..
    exact e ▸ (show Step (· = 0) (source n) (insert (upper n) (omegaTerm (n+2))) from
      .fire rfl (.refl _ _) (.refl _ _))
  have w := last 1 n
  rw [Nat.add_comm 1 n] at w
  exact .keep w (.refl _ _)

private theorem adjacent (i n) :
    Match false next (nest i n) (nest (i+1) n) := by
  induction n generalizing i with
  | zero => exact .abs (.var _)
  | succ _ ih => exact .old rfl (ih _) (.abs (.var _))

theorem endpoints (n) : Match false next (lower n) (upper n) :=
  .old rfl (adjacent 1 n) (.erase not_sol_bot)

private theorem done (i n) : pass (nest i n).raw = ident := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change inst (pass (nest (i+1) n).raw) _ = _
    rw [ih]
    rfl

theorem afterOne (n) : pass (lower n).raw = ident ∧ pass (upper n).raw = ident := by
  refine ⟨?_,done _ _⟩
  change inst (pass (nest 1 n).raw) _ = _
  rw [done]; rfl

theorem distinct (n) : ¬ Twin (lower n).raw (upper n).raw := by
  have h : Sol (lower n).raw := by
    apply Sol.back _ (passRed _)
    rw [(afterOne n).1]; exact sol_ident
  intro t
  change Twin (.ap _ bot) (.ap _ ident) at t
  cases t with
  | erase u => exact u h
  | app _ p => exact not_sol_bot ((Twin.flip p).sol sol_ident)

private theorem carry {i j l m : Nat} {b d a c : node} (h : Edge b d i j)
    (s : Sol (old l b a).raw) (t : Sol (old m d c).raw) :
    Edge (old l b a) (old m d c) i j := by
  obtain ⟨_,u,v⟩ := h
  exact ⟨_,.fn s (.under s.left u),.fn t (.under t.left v)⟩

private theorem live (i n) : Sol (nest i n).raw :=
  Sol.back (by rw [done]; exact sol_ident) (passRed _)

private theorem inner (i n k : Nat) (a : i ≤ k) (b : k < i+n) :
    Edge (nest i n) (nest (i+1) n) k (k+1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases e : i = k
    · subst k
      exact ⟨_,.root (live i (n+1)),.root (live (i+1) (n+1))⟩
    exact carry (ih (i+1) (by omega) (by omega)) (live i (n+1)) (live (i+1) (n+1))

theorem forward (n k : Nat) (h : k ≤ n) : Edge (lower n) (upper n) k (k+1) := by
  have s : Sol (lower n).raw :=
    Sol.back (by rw [(afterOne n).1]; exact sol_ident) (passRed _)
  cases k with
  | zero => exact ⟨_,.root s,.root (live 1 (n+1))⟩
  | succ k => exact carry (inner 1 n (k+1) (by omega) (by omega)) s (live 1 (n+1))

inductive Walk (n : Nat) : Nat → Nat → Prop where
  | start : Walk n 0 0
  | step {k i j} : Walk n k i → Edge (lower n) (upper n) i j → Walk n (k+1) j

theorem Walk.length {n k j} (h : Walk n k j) : j = k := by
  induction h with
  | start => rfl
  | step _ e i =>
    have d := (endpoints _).edge e
    exact Eq.trans d (congrArg Nat.succ i)

/-- Every walk between the selected contractions has length n+1,
    and one exists. Yet the endpoints agree after just one pass. -/
theorem exactLength (n k) : Walk n k (n+1) ↔ k = n+1 := by
  refine ⟨fun h => h.length.symm,?_⟩
  intro e
  rw [e]
  have aux (i : Nat) (hi : i ≤ n+1) : Walk n i i := by
    induction i with
    | zero => exact .start
    | succ i ih => exact .step (ih (by omega)) (forward n i (by omega))
  exact aux _ (Nat.le_refl _)

end Ladder
end Colour
end RangeH.Marks.Clock
