import RangeH.Data

namespace RangeH.Code
open Tm Guard

/-- Parameterized recursion. All branch programs see the *same* input
context. A recursive call may choose a new parameter. -/
theorem natProgram {P : Type} (p : P → Tm) (f : P → Nat → Tm)
    (z : C p (fun a => f a 0))
    (s : ∀ {I : Type} {u : I → Tm} (a : I → P) (n : I → Nat),
      C u (fun i => p (a i)) → C u (fun i => num (n i)) →
      (∀ b : I → P, C u (fun i => p (b i)) → C u (fun i => f (b i) (n i))) →
      C u (fun i => f (a i) (n i+1))) :
    C (fun x : P × Nat => box (p x.1) (num x.2)) (fun x => f x.1 x.2) := by
  apply C.recursive _ _ Prod.snd
  intro I u a r cr ca ih
  have cp : C u (fun i => p (a i).1) := ca.fst
  have cn : C u (fun i => num (a i).2) := ca.snd
  apply cn.byNat
  · intro J k eq
    simp only [eq]
    exact (cp.change k).thenC (z.change (fun j => (a (k j)).1))
  · intro J k m eq cm
    simp only [eq]
    refine s _ m (cp.change k) cm ?_
    intro b cb
    refine ((cr.change k).app (cb.duo cm)).post ?_
    intro j
    exact ih (k j) (b j,m j) (by simp only [eq,Nat.lt_succ_self])

theorem termProgram {P : Type} (p : P → Tm) (f : P → Tm → Tm)
    (x : ∀ {I : Type} {u : I → Tm} (a : I → P) (n : I → Nat),
      C u (fun i => p (a i)) → C u (fun i => num (n i)) →
      C u (fun i => f (a i) (v (n i))))
    (l : ∀ {I : Type} {u : I → Tm} (a : I → P) (b : I → Tm),
      C u (fun i => p (a i)) → C u (fun i => tm (b i)) →
      (∀ d : I → P, C u (fun i => p (d i)) → C u (fun i => f (d i) (b i))) →
      C u (fun i => f (a i) (lam (b i))))
    (m : ∀ {I : Type} {u : I → Tm} (a : I → P) (b c : I → Tm),
      C u (fun i => p (a i)) → C u (fun i => tm (b i)) → C u (fun i => tm (c i)) →
      C u (fun i => f (a i) (b i)) → C u (fun i => f (a i) (c i)) →
      C u (fun i => f (a i) (ap (b i) (c i)))) :
    C (fun x : P × Tm => box (p x.1) (tm x.2)) (fun x => f x.1 x.2) := by
  apply C.recursive _ _ (fun a => weight a.2)
  intro I u a r cr ca ih
  have cp : C u (fun i => p (a i).1) := ca.fst
  have ct : C u (fun i => tm (a i).2) := ca.snd
  apply ct.byTerm
  · intro J k n eq cn
    simp only [eq]
    exact x _ _ (cp.change k) cn
  · intro J k b eq cb
    simp only [eq]
    refine l _ b (cp.change k) cb ?_
    intro d cd
    refine ((cr.change k).app (cd.duo cb)).post ?_
    intro j
    exact ih (k j) (d j,b j) (by simp [eq,weight])
  · intro J k b c eq cb cc
    simp only [eq]
    refine m _ b c (cp.change k) cb cc ?_ ?_
    · refine ((cr.change k).app ((cp.change k).duo cb)).post ?_
      intro j
      exact ih (k j) ((a (k j)).1,b j) (by simp only [eq,weight]; omega)
    · refine ((cr.change k).app ((cp.change k).duo cc)).post ?_
      intro j
      exact ih (k j) ((a (k j)).1,c j) (by simp only [eq,weight]; omega)

theorem simpleTm (f : Tm → Tm)
    (x : ∀ {I : Type} {u : I → Tm} (n : I → Nat), C u (fun i => num (n i)) →
      C u (fun i => f (v (n i))))
    (l : ∀ {I : Type} {u : I → Tm} (b : I → Tm), C u (fun i => tm (b i)) →
      C u (fun i => f (b i)) → C u (fun i => f (lam (b i))))
    (m : ∀ {I : Type} {u : I → Tm} (b c : I → Tm),
      C u (fun i => tm (b i)) → C u (fun i => tm (c i)) →
      C u (fun i => f (b i)) → C u (fun i => f (c i)) →
      C u (fun i => f (ap (b i) (c i)))) : C tm f := by
  have h := termProgram (fun _ : Unit => ident) (fun _ => f)
    (fun _ n _ g => x n g) (fun a b ca cb ih => l b cb (ih a ca))
    (fun _ b c _ => m b c)
  exact h.pull (fun t => ((),t)) ((C.lit ci).duo (C.arg tm))

theorem simpleNat (f : Nat → Tm) (z : Closed (f 0))
    (s : ∀ {I : Type} {u : I → Tm} (n : I → Nat), C u (fun i => num (n i)) →
      C u (fun i => f (n i)) → C u (fun i => f (n i+1))) : C num f := by
  have h := natProgram (fun _ : Unit => ident) (fun _ => f) (C.lit z)
    (fun a n ca cn ih => s n cn (ih a ca))
  exact h.pull (fun n => ((),n)) ((C.lit ci).duo (C.arg num))

theorem addProg : C (fun x : Nat × Nat => box (num x.1) (num x.2))
    (fun x => num (x.1+x.2)) := by
  apply natProgram num (fun a b => num (a+b)) (C.arg num)
  intro I u a n ca _ ih
  exact (ih a ca).succ

theorem weightProg : C tm (fun t => num (weight t)) := by
  apply simpleTm
  · intro I u n _; exact C.lit (numClosed 1)
  · intro I u b _ ih; exact ih.succ
  · intro I u b c _ _ h k
    exact (addProg.pull (fun i => (weight (b i),weight (c i))) (h.duo k)).succ

theorem neutralProg : C tm (fun t => pick (neutralB t)) := by
  apply simpleTm
  · intro I u n _; exact C.lit (pickClosed true)
  · intro I u b _ _; exact C.lit (pickClosed false)
  · intro I u b c _ _ h _; exact h

theorem headProg : C tm (fun t => pick (headB t)) := by
  apply simpleTm
  · intro I u n _; exact C.lit (pickClosed true)
  · intro I u b _ h; exact h
  · intro I u b c hb _ _ _; exact neutralProg.pull b hb

end RangeH.Code
