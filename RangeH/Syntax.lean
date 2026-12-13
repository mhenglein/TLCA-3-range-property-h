/- Raw de Bruijn terms. The free indices above any binder depth are allowed.
   Thus the unsolvable equations will apply under binders, too. -/
namespace RangeH

inductive Tm where
  | v (i : Nat)
  | ap (f a : Tm)
  | lam (b : Tm)
  deriving DecidableEq, Repr

open Tm
infixl:70 " ·ₜ " => Tm.ap
abbrev Env := Nat → Tm

def inc (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => r n + 1

def ren (r : Nat → Nat) : Tm → Tm
  | v i => v (r i)
  | ap t u => ap (ren r t) (ren r u)
  | lam t => lam (ren (inc r) t)

abbrev wk := ren Nat.succ

def push (x : Tm) (s : Env) : Env
  | 0 => x
  | n+1 => s n

def up (s : Env) : Env := push (v 0) (fun i => wk (s i))

def sub (s : Env) : Tm → Tm
  | v i => s i
  | ap t u => ap (sub s t) (sub s u)
  | lam t => lam (sub (up s) t)

abbrev inst (t x : Tm) := sub (push x v) t

def Bdd (n : Nat) : Tm → Prop
  | v i => i < n
  | ap t u => Bdd n t ∧ Bdd n u
  | lam t => Bdd (n+1) t

abbrev Closed := Bdd 0

@[simp] theorem ren_id (t : Tm) : ren id t = t := by
  have h : inc id = id := funext fun i => by cases i <;> rfl
  induction t <;> simp_all [ren]

@[simp] theorem sub_id (t : Tm) : sub v t = t := by
  have h : up v = v := funext fun i => by cases i <;> rfl
  induction t <;> simp_all [sub]

theorem ren_ren (t : Tm) (r s : Nat → Nat) :
    ren r (ren s t) = ren (fun i => r (s i)) t := by
  induction t generalizing r s with
  | v => rfl
  | ap _ _ a b => simp only [ren, a, b]
  | lam _ a =>
    have h : (fun i => inc r (inc s i)) = inc (fun i => r (s i)) :=
      funext fun i => by cases i <;> rfl
    simp only [ren, a, h]

theorem ren_wk (t : Tm) (r : Nat → Nat) : ren (inc r) (wk t) = wk (ren r t) := by
  simp only [wk, ren_ren]
  rfl

theorem sub_ren (t : Tm) (s : Env) (r : Nat → Nat) :
    sub s (ren r t) = sub (fun i => s (r i)) t := by
  induction t generalizing s r with
  | v => rfl
  | ap _ _ a b => simp only [ren, sub, a, b]
  | lam _ a =>
    have h : (fun i => up s (inc r i)) = up (fun i => s (r i)) :=
      funext fun i => by cases i <;> rfl
    simp only [ren, sub, a, h]

theorem ren_sub (t : Tm) (r : Nat → Nat) (s : Env) :
    ren r (sub s t) = sub (fun i => ren r (s i)) t := by
  induction t generalizing r s with
  | v => rfl
  | ap _ _ a b => simp only [ren, sub, a, b]
  | lam _ a =>
    have h : (fun i => ren (inc r) (up s i)) = up (fun i => ren r (s i)) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact ren_wk (s i) r
    simp only [ren, sub, a, h]

theorem sub_wk (t : Tm) (s : Env) : sub (up s) (wk t) = wk (sub s t) := by
  simp only [wk, sub_ren, ren_sub]
  rfl

theorem inst_wk (t x : Tm) : inst (wk t) x = t := by
  rw [inst, wk, sub_ren]
  exact sub_id t

theorem sub_sub (t : Tm) (s r : Env) :
    sub s (sub r t) = sub (fun i => sub s (r i)) t := by
  induction t generalizing s r with
  | v => rfl
  | ap _ _ a b => simp only [sub, a, b]
  | lam _ a =>
    have h : (fun i => sub (up s) (up r i)) = up (fun i => sub s (r i)) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact sub_wk (r i) s
    simp only [sub, a, h]

theorem inst_up (t x : Tm) (s : Env) : inst (sub (up s) t) x = sub (push x s) t := by
  rw [inst, sub_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact inst_wk (s i) x

theorem sub_inst (t x : Tm) (s : Env) :
    sub s (inst t x) = inst (sub (up s) t) (sub s x) := by
  rw [inst_up, inst, sub_sub]
  congr 1
  funext i
  cases i <;> rfl

theorem ren_inst (t x : Tm) (r : Nat → Nat) :
    ren r (inst t x) = inst (ren (inc r) t) (ren r x) := by
  simp only [inst, ren_sub, sub_ren]
  congr 1
  funext i
  cases i <;> rfl

theorem Bdd.mapRen {n m : Nat} {t : Tm} (h : Bdd n t) {r : Nat → Nat}
    (hr : ∀ i, i < n → r i < m) : Bdd m (RangeH.ren r t) := by
  induction t generalizing n m r with
  | v i => exact hr i h
  | ap _ _ a b => exact ⟨a h.1 hr, b h.2 hr⟩
  | lam _ a =>
    apply a h (r := inc r)
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (hr i (Nat.lt_of_succ_lt_succ hi))

theorem Bdd.mapSub {n m : Nat} {t : Tm} (h : Bdd n t) {s : Env}
    (hs : ∀ i, i < n → Bdd m (s i)) : Bdd m (RangeH.sub s t) := by
  induction t generalizing n m s with
  | v i => exact hs i h
  | ap _ _ a b => exact ⟨a h.1 hs, b h.2 hs⟩
  | lam _ a =>
    apply a h (s := up s)
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact (hs i (Nat.lt_of_succ_lt_succ hi)).mapRen (r := Nat.succ) (fun _ hi => Nat.succ_lt_succ hi)

theorem Bdd.fix {n : Nat} {t : Tm} (h : Bdd n t) {s : Env}
    (hs : ∀ i, i < n → s i = v i) : sub s t = t := by
  induction t generalizing n s with
  | v i => exact hs i h
  | ap _ _ a b => rw [sub, a h.1 hs, b h.2 hs]
  | lam _ a =>
    rw [sub, a h]
    intro i hi
    cases i with
    | zero => rfl
    | succ i => change wk (s i) = _; rw [hs i (Nat.lt_of_succ_lt_succ hi)]; rfl

theorem Closed.fixed {t : Tm} (h : Closed t) (s : Env) : sub s t = t :=
  h.fix (fun i hi => by omega)

theorem Closed.weak {t : Tm} (h : Closed t) (r : Nat → Nat) : ren r t = t := by
  rw [← sub_id (ren r t), sub_ren, h.fixed]

def ident := lam (v 0)
def delta := lam (ap (v 0) (v 0))
def bot := ap delta delta

end RangeH
