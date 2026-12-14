import extension.Rounds

/- A one-step parallel fork with comparable outcomes can require
   arbitrarily many simultaneous complete developments to agree.
   Both sides in this example do normalize to I. -/
namespace RangeH.Marks
open Tm Code Frontier

namespace Peak

/-- Left-associated string of n+1 identities. -/
def ids : Nat → Tm
  | 0 => ident
  | n+1 => ap (ids n) ident

/-- n identities followed by the constant function λ_.I. -/
def wait : Nat → Tm
  | 0 => lam ident
  | n+1 => ap (ids n) (lam ident)

/-- A delayed identity retaining a marker d until its last contraction. -/
def cell (d : Tm) : Nat → Tm
  | 0 => ident
  | n+1 => ap (wait n) d

/-- The two orders of nesting allow one choice of parallel redexes
    to advance the first chain and another to advance the second. -/
def inner : Nat → Tm → Tm
  | 0, x => x
  | n+1, x => inner n (ap (cell bot n) x)

def outer : Nat → Tm
  | 0 => ident
  | n+1 => ap (cell ident n) (outer n)

private theorem idsPass (n) : pass (ids (n+1)) = ids n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ap (pass (ids (n+1))) ident = ap (ids n) ident
    rw [ih]

private theorem waitPass (n) : pass (wait (n+1)) = wait n := by
  cases n with
  | zero => rfl
  | succ n =>
    change ap (pass (ids (n+1))) (lam ident) = _
    rw [idsPass]; rfl

private theorem cellPass {d} (hd : pass d = d) (n) : pass (cell d (n+1)) = cell d n := by
  cases n with
  | zero => rfl
  | succ n =>
    change ap (pass (wait (n+1))) (pass d) = ap (wait n) d
    rw [waitPass,hd]

private theorem innerPass (n x) : pass (inner (n+1) x) = inner n (pass x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [inner,ih]
    change inner n (ap (pass (cell bot (n+1))) (pass x)) = _
    rw [cellPass (show pass bot = bot by rfl)]; rfl

private theorem outerPass (n) : pass (outer (n+1)) = outer n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ap (pass (cell ident (n+1))) (pass (outer (n+1))) = _
    rw [cellPass (show pass ident = ident by rfl),ih]; rfl

private theorem cellClosed {d} (cd : Closed d) (n) : Closed (cell d n) := by
  have h (k) : Closed (ids k) := by
    induction k with
    | zero => exact ci
    | succ _ ih => exact ⟨ih,ci⟩
  have w (k) : Closed (wait k) := by
    cases k with
    | zero => exact embed ci 1
    | succ k => exact ⟨h k,embed ci 1⟩
  cases n with
  | zero => exact ci
  | succ n => exact ⟨w n,cd⟩

private theorem innerSub (n x s) : sub s (inner n x) = inner n (sub s x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [inner,ih,sub,(cellClosed co n).fixed,inner]

private theorem innerBdd (n) {x} (h : Bdd 1 x) : Bdd 1 (inner n x) := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih => exact ih ⟨embed (cellClosed co n) 1,h⟩

private theorem outerClosed (n) : Closed (outer n) := by
  induction n with
  | zero => exact ci
  | succ n ih => exact ⟨cellClosed ci n,ih⟩

/-- C is the complete development of B. Contracting just the inner
    application of A while developing B gives B again. -/
def c (n) := lam (inner (n+1) (v 0))
def b (n) := lam (ap (c n) (ap (cell bot (n+1)) (v 0)))
def f (n : Nat) (d t : Tm) := lam (ap (lam (ap (v 0) (ap (cell d n) (v 1)))) t)
def a (n) := f (n+1) bot (b n)
def source (n) := ap (f (n+1) ident (a n)) (outer (n+2))
def side (n) (d : Tm) := ap (f (n+1) d (b n)) (outer (n+2))

private theorem cClosed (n) : Closed (c n) := innerBdd _ (Nat.zero_lt_succ _)
private theorem bClosed (n) : Closed (b n) :=
  ⟨embed (cClosed _) 1,embed (cellClosed co _) 1,Nat.zero_lt_succ _⟩

private theorem fClosed (n) {d t} (cd : Closed d) (ct : Closed t) : Closed (f n d t) :=
  ⟨⟨show Bdd 2 (v 0) from Nat.zero_lt_succ _,embed (cellClosed cd _) 2,
    show Bdd 2 (v 1) from Nat.lt_succ_self _⟩,embed ct 1⟩

private theorem sourceClosed (n) : Closed (source n) :=
  ⟨fClosed _ ci (fClosed _ co (bClosed _)),outerClosed _⟩

private theorem bPass (n) : pass (b n) = c n := by
  change lam (inst (pass (inner (n+1) (v 0))) (ap (pass (cell bot (n+1))) (v 0))) = _
  rw [innerPass,cellPass (show pass bot = bot by rfl),inst,innerSub]
  rfl

private theorem stepA (n) : Par (a n) (b n) := by
  have red : Par (b n) (c n) := bPass n ▸ Par.complete_refl _
  have h := Par.beta (Par.refl (ap (v 0) (ap (cell bot (n+1)) (v 1)))) red
  rw [inst,sub,sub,sub,(cellClosed co _).fixed] at h
  exact .lam h

private theorem right (n) : Par (source n) (side n ident) :=
  .ap (.lam (.ap (.refl _) (stepA n))) (.refl _)

private theorem left (n) : Par (source n) (side n bot) := by
  have out : Par (outer (n+2)) (outer (n+1)) := outerPass (n+1) ▸ Par.complete_refl _
  have h := Par.beta (Par.refl (ap (v 0) (ap (cell ident (n+1)) (v 1)))) (Par.refl (a n))
  rw [inst,sub,sub,sub,(cellClosed ci _).fixed] at h
  have g := Par.beta h out
  change Par _ (inst (ap (a n) (ap (cell ident (n+1)) (v 0))) _) at g
  have ha : Closed (a n) := fClosed _ co (bClosed _)
  rw [inst,sub,ha.fixed,sub,(cellClosed ci _).fixed] at g
  exact g

private theorem ordered (n) : Approx (side n bot) (side n ident) := by
  have p : Approx (cell bot (n+1)) (cell ident (n+1)) :=
    .app (.refl _ _) (.erase not_sol_bot (by simp))
  exact .app (.abs (.app (.abs (.app (.refl _ _) (.app p (.refl _ _)))) (.refl _ _)))
    (.refl _ _)

def middle (n : Nat) (d : Tm) :=
  inner (n+1) (ap (cell d n) (outer (n+1)))

private theorem one {d} (cd : Closed d) (hd : pass d = d) (n) :
    pass (side n d) = ap (c n) (ap (cell d n) (outer (n+1))) := by
  change inst (inst (ap (v 0) (ap (pass (cell d (n+1))) (v 1))) (pass (b n)))
    (pass (outer (n+2))) = _
  have h : inst (ap (v 0) (ap (cell d n) (v 1))) (c n) =
      ap (c n) (ap (cell d n) (v 0)) := by
    rw [inst,sub,sub,sub,(cellClosed cd _).fixed]; rfl
  rw [cellPass hd,bPass,outerPass,h]
  rw [inst,sub,(cClosed _).fixed,sub,(cellClosed cd _).fixed]; rfl

private theorem two {d} (cd : Closed d) (hd : pass d = d) (n) :
    passes 2 (side (n+1) d) = middle n d := by
  change pass (pass _) = _
  rw [one cd hd]
  change inst (pass (inner (n+2) (v 0))) (ap (pass (cell d (n+1))) (pass (outer (n+2)))) = _
  rw [innerPass,cellPass hd,outerPass,inst,innerSub]; rfl

private theorem advance {d} (hd : pass d = d) (n) :
    pass (middle (n+1) d) = middle n d := by
  rw [middle,innerPass]
  change inner (n+1) (ap (pass (cell d (n+1))) (pass (outer (n+2)))) = _
  rw [cellPass hd,outerPass]; rfl

private theorem arrive {d} (cd : Closed d) (hd : pass d = d) (n) :
    passes (n+2) (side (n+2) d) = middle 1 d := by
  have steps (k) : passes k (middle (k+1) d) = middle 1 d := by
    induction k with
    | zero => rfl
    | succ k ih => rw [passes,advance hd]; exact ih
  rw [passesSum,two cd hd,steps]

private theorem different : ¬ Twin (middle 1 bot) (middle 1 ident) := by
  have s : Sol (middle 1 bot) := sol_ident.back (passesRed _ 2)
  intro h
  cases h with
  | erase u _ => exact u s
  | app _ h =>
    have s : Sol (ap (cell bot 1) (ap (cell bot 1) (outer 2))) :=
      sol_ident.back (passesRed _ 2)
    cases h with
    | erase u _ => exact u s
    | app _ h =>
      have s : Sol (ap (cell bot 1) (outer 2)) := sol_ident.back (passesRed _ 2)
      cases h with
      | erase u _ => exact u s
      | app h _ =>
        cases h with
        | erase u _ => exact u s.left
        | app _ e => exact H.neBot (Twin.flip e).eqH

private theorem finish {d} (cd : Closed d) (hd : pass d = d) (n) :
    passes (n+4) (side (n+2) d) = ident := by
  rw [show n + 4 = 2 + (n+2) by omega,passesSum,arrive cd hd n]
  rfl

end Peak
/-- A single parallel join supplies both returns of length two. -/
theorem valleyReturns {x z w} (l : Par x w) (r : Par z w) :
    Timed 2 1 z x ∧ Dual 2 1 z x :=
  ⟨⟨_,.step r (.step (Par.complete_of_par l) (.nil _)),.refl _ _⟩,
   ⟨_,.step l (.step (Par.complete_of_par r) (.nil _)),.refl _ _⟩⟩

/-- A shorter return than either one in valleyReturns exists exactly
    when the next two-sided comparison succeeds. -/
theorem shortcut {x z} (e : Approx x z) :
    (∃ m q, m < 2 ∧ Return m q z x) ↔ Twin (pass x) (pass z) := by
  constructor
  · rintro ⟨_,_,lt,h⟩
    exact h.one e (by omega)
  · intro t
    exact ⟨1,1,by omega,.inl ((timedTwin e 1).mpr t)⟩

open Peak in
/-- No bound in terms of the lengths of the two branches suffices.
    Even with one step on each side of both a peak and a valley, the
    first two-sided agreement can take exactly n+3 complete passes.
    Every term structurally above the first normalizes to I. -/
theorem delayedPeak (n : Nat) :
    ∃ t x z w, Closed t ∧ Par t x ∧ Par t z ∧ Par x w ∧ Par z w ∧ Approx x z ∧
      (∀ k, k < n+3 → ¬ Twin (passes k x) (passes k z)) ∧
      passes (n+3) x = passes (n+3) z ∧
      passes (n+4) x = ident ∧ passes (n+4) z = ident ∧
      ∀ y, Approx x y → passes (n+4) y = ident := by
  have l := left (n+2)
  have r := right (n+2)
  have p := ordered (n+2)
  have d := Peak.finish co (by rfl) n
  have g := Peak.finish ci (by rfl) n
  refine ⟨_,_,_,_,sourceClosed _,l,r,Par.complete_of_par l,Par.complete_of_par r,
    p,?_,?_,d,g,?_⟩
  · intro k lt h
    obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le (show k ≤ n+2 by omega)
    have s := twinInterval (passesApprox (forgetTwin h) m)
      (passesApprox (forgetTwin h.flip) m) (.refl _ _)
    rw [← passesSum,← passesSum,Nat.add_comm m,← eq,arrive co (by rfl),arrive ci (by rfl)] at s
    exact different s
  · rw [show n+3 = 1+(n+2) by omega,passesSum 1,passesSum 1,
      arrive co (by rfl),arrive ci (by rfl)]
    rfl
  · intro y e
    have h := passesApprox e (n+4)
    rw [d] at h
    generalize passes (n+4) y = t at h ⊢
    unfold ident at h
    cases h with
    | erase u _ => exact (u sol_ident).elim
    | abs t =>
      cases t with
      | erase u _ => exact (u (.var 0 [])).elim
      | var => rfl


/-- The minimality condition in Tight cannot be tested using just
    a fixed finite number of simultaneous developments. Both returns
    are present. At stage n+2 a shorter return first becomes possible. -/
theorem delayedShortcut (n : Nat) :
    ∃ x z, Closed x ∧ Closed z ∧ Approx x z ∧ Timed 2 1 z x ∧ Dual 2 1 z x ∧
      (∀ k, (∃ m q, m < 2 ∧ Return m q (passes k z) (passes k x)) ↔ n+2 ≤ k) ∧
      ∀ y, Approx x y → Approx y z → H y ident := by
  obtain ⟨t,x,z,w,ct,l,r,p,q,e,ne,eq,_,_,mid⟩ := delayedPeak n
  obtain ⟨i,j⟩ := valleyReturns p q
  refine ⟨x,z,l.red.bdd ct,r.red.bdd ct,e,i,j,fun k => ?_,
    fun y a _ => (passesRed y (n+4)).eqH.trans (by rw [mid y a]; exact .refl _)⟩
  rw [shortcut (passesApprox e k)]
  change Twin (passes 1 (passes k x)) (passes 1 (passes k z)) ↔ _
  rw [← passesSum,← passesSum]
  constructor
  · intro h
    exact Nat.le_of_not_lt (fun lt => ne _ (by omega) h)
  · intro le
    obtain ⟨a,u⟩ := Nat.exists_eq_add_of_le (show n+3 ≤ 1+k by omega)
    rw [u,Nat.add_comm (n+3),passesSum a,passesSum a,eq]
    exact .refl _ _

end RangeH.Marks
