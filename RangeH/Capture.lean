import RangeH.Theory

/- A small variation on Polonsky's §6.5 test. Use a bound on both the
lambda prefix and the argument count. Flush any remaining constant
functions with that many copies of I at the end of the same block. -/
namespace RangeH
open Tm

def pad : Nat → Tm
  | 0 => ident
  | n+1 => lam (pad n)

def many (x : Tm) : Nat → Tm → Tm
  | 0, t => t
  | n+1, t => many x n (ap t x)

def block (k : Nat) (t : Tm) := many ident k (many bot k (ap t (pad k)))

theorem padClosed (n : Nat) : Closed (pad n) := by
  suffices ∀ m, Bdd m (pad n) from this 0
  induction n with
  | zero => intro m; exact Nat.zero_lt_succ _
  | succ _ ih => intro m; exact ih (m+1)

theorem ci : Closed ident := Nat.zero_lt_succ _
theorem co : Closed bot := by simp [Closed,bot,delta,Bdd]

theorem manyClosed {x t : Tm} (hx : Closed x) (ht : Closed t) (n) : Closed (many x n t) := by
  induction n generalizing t with
  | zero => exact ht
  | succ _ ih => exact ih ⟨ht,hx⟩

theorem blockClosed {t} (h : Closed t) (k) : Closed (block k t) :=
  manyClosed ci (manyClosed co (t := ap t (pad k)) ⟨h,padClosed _⟩ _) _

theorem manyCongr {a b} (h : H a b) (x n) : H (many x n a) (many x n b) := by
  induction n generalizing a b with
  | zero => exact h
  | succ _ ih => exact ih (.app h (.refl _))

theorem blockCongr {a b} (h : H a b) (k) : H (block k a) (block k b) :=
  manyCongr (manyCongr (.app h (.refl _)) _ _) _ _

theorem manyAdd (x t n m) : many x (n+m) t = many x m (many x n t) := by
  induction n generalizing t with
  | zero => simp [many]
  | succ n ih => rw [Nat.succ_add, many, ih, many]

theorem manyBot (x n) : H (many x n bot) bot := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (manyCongr (H.botApp x) x n).trans ih

theorem padApp (n : Nat) (x) : H (ap (pad (n+1)) x) (pad n) := by
  have e := H.beta (pad n) x
  rw [inst,(padClosed n).fixed] at e
  exact e

theorem padMany (x n m) : H (many x n (pad (n+m))) (pad m) := by
  induction n with
  | zero => simp only [Nat.zero_add,many]; exact .refl _
  | succ n ih =>
    rw [Nat.succ_add,many]
    exact (manyCongr (padApp _ _) x n).trans ih

theorem manyI (n) : H (many ident n ident) ident := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (manyCongr (H.beta (v 0) ident) ident n).trans ih

theorem blockI (k) : H (block k ident) ident := by
  have h := padMany bot k 0
  exact (manyCongr ((manyCongr (H.beta (v 0) (pad k)) bot k).trans h) ident k).trans (manyI k)

theorem blockBot (k) : H (block k bot) bot :=
  (manyCongr ((manyCongr (H.botApp _) _ _).trans (manyBot bot k)) ident k).trans (manyBot ident k)

def weight : Tm → Nat
  | v _ => 1
  | ap f x => weight f + weight x + 1
  | lam b => weight b + 1

def Result (t : Tm) := H t ident ∨ H t bot

theorem Result.back {a b} (h : Result b) (e : H a b) : Result a :=
  h.imp (fun p => e.trans p) (fun p => e.trans p)

theorem flush (r d k : Nat) (h : r ≤ k) :
    Result (many ident k (many bot d (pad r))) := by
  by_cases hr : d ≤ r
  · have hr' : r = d + (r-d) := by omega
    have he : k = (r-d) + (k-(r-d)) := by omega
    have a : H (many bot d (pad r)) (pad (r-d)) := by
      simpa only [← hr'] using padMany bot d (r-d)
    left
    apply (manyCongr a ident k).trans
    rw [he,manyAdd]
    exact (manyCongr (padMany ident (r-d) 0) ident _).trans (manyI _)
  · obtain ⟨m,hm⟩ : ∃ m, d = r + (m+1) := ⟨d-r-1,by omega⟩
    rw [hm,manyAdd,many]
    have a : H (ap (many bot r (pad r)) bot) bot :=
      (H.app (padMany bot r 0) (.refl _)).trans (H.beta (v 0) bot)
    right
    exact (manyCongr ((manyCongr a _ _).trans (manyBot bot m)) ident k).trans (manyBot ident k)

/-- A neutral head selected by a substitution of pads and bottom.
    Each old argument uses up at most one pad. -/
theorem Neutral.capture {t} (n : Neutral t) (s : Env) (k : Nat)
    (hs : ∀ i, s i = pad k ∨ s i = bot) (hk : weight t ≤ k) :
    H (sub s t) bot ∨ ∃ r, r ≤ k ∧ k < r + weight t ∧ H (sub s t) (pad r) := by
  induction n with
  | var i =>
    rcases hs i with h|h
    · right
      exact ⟨k,Nat.le_refl _,by simp [weight],by rw [sub,h]; exact .refl _⟩
    · left; rw [sub,h]; exact .refl _
  | @app f x _ ih =>
    simp only [weight] at hk ⊢
    rcases ih (by omega) with h|⟨r,hr,b,e⟩
    · exact .inl ((H.app h (.refl _)).trans (H.botApp _))
    · cases r with
      | zero => omega
      | succ r =>
        exact .inr ⟨r,by omega,by omega,(H.app e (.refl _)).trans (padApp _ _)⟩

theorem Hnf.capture {t} (n : Hnf t) (s : Env) (k d : Nat)
    (hs : ∀ i, s i = pad k ∨ s i = bot) (hk : weight t ≤ d) (hd : d ≤ k) :
    Result (many ident k (many bot d (sub s t))) := by
  induction n generalizing s d with
  | neu g =>
    rcases g.capture s k hs (by omega) with h|⟨r,hr,_,e⟩
    · right
      exact (manyCongr ((manyCongr h _ _).trans (manyBot bot d)) _ _).trans (manyBot _ _)
    · exact (flush r d k hr).back (manyCongr (manyCongr e _ _) _ _)
  | @abs b _ ih =>
    rw [weight] at hk
    cases d with
    | zero => omega
    | succ d =>
      have e := H.beta (sub (up s) b) bot
      rw [inst_up] at e
      have g : ∀ i, push bot s i = pad k ∨ push bot s i = bot := by
        intro i
        cases i with
        | zero => exact .inr rfl
        | succ i => exact hs i
      exact (ih _ d g (by omega) (by omega)).back (manyCongr (manyCongr e bot d) ident k)

theorem Neutral.openOnly {t} (h : Neutral t) : ¬ Closed t := by
  induction h with
  | var i => exact Nat.not_lt_zero i
  | app _ ih => exact fun h => ih h.1

theorem capture {t u} (ht : Closed t) (r : Red t u) (h : Hnf u) {k}
    (hk : weight u ≤ k) : Result (block k t) := by
  have hu := r.bdd ht
  refine Result.back ?_ (blockCongr r.eqH k)
  cases h with
  | neu n => exact (n.openOnly hu).elim
  | @abs b h =>
    have q := H.beta (sub (up (fun _ => bot)) b) (pad k)
    rw [inst_up] at q
    have he : sub (up (fun _ => bot)) b = b :=
      Tm.lam.inj (Closed.fixed (t := lam b) hu (fun _ => bot))
    rw [he] at q
    have hs : ∀ i, push (pad k) (fun _ => bot) i = pad k ∨
        push (pad k) (fun _ => bot) i = bot := by intro i; cases i <;> simp [push]
    rw [weight] at hk
    exact (h.capture _ k k hs (by omega) (Nat.le_refl _)).back
      (manyCongr (manyCongr q bot k) ident k)

end RangeH
