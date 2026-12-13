import RangeH.Programs
import RangeH.Search
namespace RangeH.Code
open Tm Guard

def num : Nat → Tm
  | 0 => box (pick false) ident
  | n+1 => box (pick true) (num n)

def tm : Tm → Tm
  | v i => box (pick false) (num i)
  | lam b => box (pick true) (box (pick false) (tm b))
  | ap f a => box (pick true) (box (pick true) (box (tm f) (tm a)))

theorem numClosed (n) : Closed (num n) := by
  induction n with
  | zero => exact boxBdd (pickClosed _) ci
  | succ _ ih => exact boxBdd (pickClosed _) ih

theorem tmClosed (t) : Closed (tm t) := by
  induction t with
  | v => exact boxBdd (pickClosed _) (numClosed _)
  | lam _ ih => exact boxBdd (pickClosed _) (boxBdd (pickClosed _) ih)
  | ap _ _ ih ik => exact boxBdd (pickClosed _) (boxBdd (pickClosed _) (boxBdd ih ik))

variable {I : Type} {u f : I → Tm} {n : I → Nat} {t a : I → Tm}

theorem C.succ (h : C u (fun i => num (n i))) : C u (fun i => num (n i+1)) :=
  (C.lit (pickClosed true)).duo h
theorem C.vr (h : C u (fun i => num (n i))) : C u (fun i => tm (v (n i))) :=
  (C.lit (pickClosed false)).duo h
theorem C.abs (h : C u (fun i => tm (t i))) : C u (fun i => tm (lam (t i))) :=
  (C.lit (pickClosed true)).duo ((C.lit (pickClosed false)).duo h)
theorem C.node (h : C u (fun i => tm (t i))) (k : C u (fun i => tm (a i))) :
    C u (fun i => tm (ap (t i) (a i))) :=
  (C.lit (pickClosed true)).duo ((C.lit (pickClosed true)).duo (h.duo k))

theorem C.pull {A : Type} {s g : A → Tm} (p : C s g) (a : I → A)
    (h : C u (fun i => s (a i))) : C u (fun i => g (a i)) := h.thenC (p.change a)

theorem C.split {b : I → Bool} (h : C u (fun i => pick (b i)))
    (l : ∀ {J : Type} (k : J → I), (∀ j, b (k j) = false) →
      C (fun j => u (k j)) (fun j => f (k j)))
    (r : ∀ {J : Type} (k : J → I), (∀ j, b (k j) = true) →
      C (fun j => u (k j)) (fun j => f (k j))) : C u f :=
  h.branch (l (fun j : {i // b i = false} => j.val) (fun j => j.property))
    (r (fun j : {i // b i = true} => j.val) (fun j => j.property))

theorem C.byNat (h : C u (fun i => num (n i)))
    (z : ∀ {J : Type} (k : J → I), (∀ j, n (k j) = 0) →
      C (fun j => u (k j)) (fun j => f (k j)))
    (s : ∀ {J : Type} (k : J → I) (m : J → Nat), (∀ j, n (k j) = m j + 1) →
      C (fun j => u (k j)) (fun j => num (m j)) →
      C (fun j => u (k j)) (fun j => f (k j))) : C u f := by
  have p : C u (fun i => pick (decide (0 < n i))) := by
    refine (h.app (C.lit (pickClosed false))).post ?_
    intro i; cases n i <;> exact projL _ _
  apply p.split
  · intro J k hk
    apply z k
    intro j
    have a := hk j
    simp at a
    omega
  · intro J k hk
    have e : ∀ j, n (k j) = n (k j) - 1 + 1 := by
      intro j
      have a := hk j
      simp at a
      omega
    apply s k _ e
    refine ((h.change k).app (C.lit (pickClosed true))).post ?_
    intro j
    conv => lhs; rw [e j]
    exact projR _ _

def isCtor : Tm → Bool
  | v _ => false
  | _ => true

def isApp : Tm → Bool
  | ap _ _ => true
  | _ => false

theorem C.byTerm (h : C u (fun i => tm (t i)))
    (x : ∀ {J : Type} (k : J → I) (m : J → Nat), (∀ j, t (k j) = v (m j)) →
      C (fun j => u (k j)) (fun j => num (m j)) →
      C (fun j => u (k j)) (fun j => f (k j)))
    (l : ∀ {J : Type} (k : J → I) (b : J → Tm), (∀ j, t (k j) = lam (b j)) →
      C (fun j => u (k j)) (fun j => tm (b j)) →
      C (fun j => u (k j)) (fun j => f (k j)))
    (p : ∀ {J : Type} (k : J → I) (a b : J → Tm), (∀ j, t (k j) = ap (a j) (b j)) →
      C (fun j => u (k j)) (fun j => tm (a j)) →
      C (fun j => u (k j)) (fun j => tm (b j)) →
      C (fun j => u (k j)) (fun j => f (k j))) : C u f := by
  have tag : C u (fun i => pick (isCtor (t i))) := by
    refine (h.app (C.lit (pickClosed false))).post ?_
    intro i; cases t i <;> exact projL _ _
  apply tag.split
  · intro J k hk
    have e : ∀ j, ∃ n, t (k j) = v n := by
      intro j
      have d := hk j
      cases z : t (k j) with
      | v m => exact ⟨m,rfl⟩
      | lam | ap => rw [z] at d; cases d
    let m := fun j => Classical.choose (e j)
    have eq : ∀ j, t (k j) = v (m j) := fun j => Classical.choose_spec (e j)
    apply x k m eq
    refine ((h.change k).app (C.lit (pickClosed true))).post ?_
    intro j; rw [eq]; exact projR _ _
  · intro J k hk
    have tag2 : C (fun j => u (k j)) (fun j => pick (isApp (t (k j)))) := by
      refine (((h.change k).app (C.lit (pickClosed true))).app (C.lit (pickClosed false))).post ?_
      intro j
      have d := hk j
      cases e : t (k j) with
      | v => rw [e] at d; cases d
      | lam | ap => exact ((projR _ _).ap (.refl _)).trans (projL _ _)
    apply tag2.split
    · intro L r hr
      have e : ∀ j, ∃ b, t (k (r j)) = lam b := by
        intro j
        have d := hk (r j)
        have g := hr j
        cases z : t (k (r j)) with
        | v => rw [z] at d; cases d
        | lam b => exact ⟨b,rfl⟩
        | ap => rw [z] at g; cases g
      let b := fun j => Classical.choose (e j)
      have eq : ∀ j, t (k (r j)) = lam (b j) := fun j => Classical.choose_spec (e j)
      apply l (fun j => k (r j)) b eq
      refine (((h.change (fun j => k (r j))).app (C.lit (pickClosed true))).app
        (C.lit (pickClosed true))).post ?_
      intro j; rw [eq]; exact ((projR _ _).ap (.refl _)).trans (projR _ _)
    · intro L r hr
      have e : ∀ j, ∃ d : Tm × Tm, t (k (r j)) = ap d.1 d.2 := by
        intro j
        have g := hr j
        cases z : t (k (r j)) with
        | v | lam => rw [z] at g; cases g
        | ap a b => exact ⟨(a,b),rfl⟩
      let d := fun j => Classical.choose (e j)
      have eq : ∀ j, t (k (r j)) = ap (d j).1 (d j).2 := fun j => Classical.choose_spec (e j)
      have pp : C (fun j => u (k (r j))) (fun j => box (tm (d j).1) (tm (d j).2)) := by
        refine (((h.change (fun j => k (r j))).app (C.lit (pickClosed true))).app
          (C.lit (pickClosed true))).post ?_
        intro j; rw [eq]; exact ((projR _ _).ap (.refl _)).trans (projR _ _)
      exact p (fun j => k (r j)) _ _ eq pp.fst pp.snd

end RangeH.Code
