import extension.FixedOperator

/- Minimize a weighted live size of the top of a nonflat interval.
   Even though the original root test is closed, take this minimum
   over arbitrary terms to allow descent under binders. -/
namespace RangeH.Marks.Clock.TwoEvent.Minimum
open Tm Frontier

variable {a m t x y z b u f g : Tm} {C : Tm → Tm}

structure Bad (a m t : Tm) : Prop where
  first : Approx a m
  last : Approx m t
  equal : H a t
  different : ¬ H a m

/- Charge one per live leaf and c for every other live node.
    The case c = 0 counts just variable occurrences. -/
open Classical in
noncomputable def mass (c : Nat) : Tm → Nat
  | v _ => 1
  | lam t => if Sol (lam t) then mass c t + c else 0
  | ap f x => if Sol (ap f x) then mass c f + mass c x + c else 0

variable {c : Nat}

theorem massZero : mass c t = 0 ↔ ¬ Sol t := by
  induction t with
  | v i => simp [mass,show Sol (v i) from .var _ _]
  | lam t i =>
    rw [mass]
    split
    · rename_i h
      have d : Sol t := by cases h with | under r => exact r
      have := mt i.mp (fun k => k d)
      exact iff_of_false (by omega) (fun k => k h)
    exact iff_of_true rfl (by assumption)
  | ap f a i _ =>
    rw [mass]
    split
    · rename_i h
      have := mt i.mp (fun k => k h.left)
      exact iff_of_false (by omega) (fun k => k h)
    exact iff_of_true rfl (by assumption)

theorem massOne (t : Tm) : mass 1 t = liveSize t := by
  induction t <;> simp_all [mass,liveSize]

theorem compareMass (c) (e : Approx x y) :
    mass c x < mass c y ∨ (mass c x = mass c y ∧ Twin x y) := by
  have dead {x y} (p : ¬ Sol x) :
      mass c x < mass c y ∨ (mass c x = mass c y ∧ Twin x y) := by
    rw [massZero.mpr p]
    by_cases d : mass c y = 0
    · exact .inr ⟨d.symm,.erase p (fun _ => massZero.mp d)⟩
    exact .inl (by omega)
  induction e with
  | var => exact .inr ⟨rfl,.var _⟩
  | erase d => exact dead d
  | @abs b _ p i =>
    by_cases s : Sol (lam b)
    · rw [mass,mass,if_pos s,if_pos ((Shape.abs p).sol s)]
      rcases i with l|⟨_,h⟩
      · exact .inl (by omega)
      exact .inr ⟨by omega,.abs h⟩
    exact dead s
  | @app f _ a _ p q i j =>
    by_cases s : Sol (ap f a)
    · rw [mass,mass,if_pos s,if_pos ((Shape.app p q).sol s)]
      rcases i with l|⟨_,h⟩ <;> rcases j with r|⟨_,k⟩
      · exact .inl (by omega)
      · exact .inl (by omega)
      · exact .inl (by omega)
      exact .inr ⟨by omega,.app h k⟩
    exact dead s

def Least (c : Nat) (t : Tm) := ∀ ⦃x y z⦄, Bad x y z → mass c t ≤ mass c z

/-- A single maximal proper pruning, modulo two-sided erasure. -/
structure Cover (x y : Tm) : Prop where
  below : Approx x y
  proper : ¬ Twin x y
  tight : ∀ ⦃z⦄, Approx x z → Approx z y → Twin x z ∨ Twin z y

theorem Bad.live (h : Bad a m t) : Sol m := by
  apply Classical.byContradiction
  intro e
  exact h.different (.uns (fun s => e (h.first.sol s)) e)

theorem Bad.reduct (h : Bad a m t) (p : Red t z) :
    ∃ x y, Red a x ∧ Red m y ∧ Bad x y z := by
  obtain ⟨y,q,j⟩ := followRight h.last p
  obtain ⟨x,r,i⟩ := followRight h.first q
  exact ⟨_,_,r,q,i,j,r.eqH.symm.trans (h.equal.trans p.eqH),
    fun e => h.different (r.eqH.trans (e.trans q.eqH.symm))⟩

theorem Least.noShrink (v : Least c t) (h : Bad a m t) (p : Red t z) :
    mass c t ≤ mass c z := by
  obtain ⟨_,_,_,_,e⟩ := h.reduct p
  exact v e

theorem Least.support (v : Least c t) (h : Bad a m t) : Support t t := by
  obtain ⟨x,i⟩ := supportExists a
  obtain ⟨y,j⟩ := supportExists m
  obtain ⟨z,k⟩ := supportExists t
  have e : Bad x y z := ⟨i.mono j h.first,j.mono k h.last,
    i.2.1.eqH.trans (h.equal.trans k.2.1.eqH.symm),
    fun d => h.different (i.2.1.eqH.symm.trans (d.trans j.2.1.eqH))⟩
  have w := (compareMass c k.1).resolve_left (Nat.not_lt_of_ge (v e))
  exact ⟨.refl _ _,.refl _,fun _ p q => approxTrans (forgetTwin w.2.flip) (k.2.2 p q)⟩

private theorem minimum (c) (b : Bad a m t) : ∃ x y z, Bad x y z ∧ Least c z := by
  generalize e : mass c t = n
  induction n using Nat.strongRecOn generalizing a m t with
  | ind n ih =>
    by_cases good : Least c t
    · exact ⟨_,_,_,b,good⟩
    apply Classical.byContradiction
    intro bad
    apply good
    intro x y z h
    exact Nat.le_of_not_lt fun lt => bad (ih _ (e ▸ lt : mass c z < n) h rfl)

theorem raiseMiddle (b : Bad a m t) (v : Least c t) :
    ∃ y, Bad a y t ∧ Cover y t := by
  generalize d : mass c t - mass c m = n
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    by_cases ok : Cover m t
    · exact ⟨_,b,ok⟩
    apply Classical.byContradiction
    intro no
    apply ok
    refine ⟨b.last,fun e => b.different (b.equal.trans e.eqH.symm),?_⟩
    intro z i j
    rcases compareMass c i with l|⟨_,h⟩
    · rcases compareMass c j with r|⟨_,h⟩
      · have e : Bad a z t :=
          ⟨approxTrans b.first i,j,b.equal,fun h =>
            (Nat.not_lt_of_ge (v ⟨b.first,i,h,b.different⟩)) r⟩
        exact (no (ih _ (show mass c t - mass c z < n by omega) e rfl)).elim
      exact .inr h
    exact .inl h

def Refined (c : Nat) (t : Tm) :=
  Least c t ∧ ∀ ⦃x y z⦄, Bad x y z → mass c z ≤ mass c t → mass 1 t ≤ mass 1 z

private theorem refineLeast (b : Bad a m t) (v : Least c t) :
    ∃ x y z, Bad x y z ∧ Refined c z := by
  generalize e : mass 1 t = n
  induction n using Nat.strongRecOn generalizing a m t with
  | ind n ih =>
    by_cases k : Refined c t
    · exact ⟨_,_,_,b,k⟩
    apply Classical.byContradiction
    intro no
    apply k
    refine ⟨v,?_⟩
    intro x y z h l
    have w : Least c z := fun _ _ _ p => Nat.le_trans l (v p)
    exact Nat.le_of_not_lt fun lt => no (ih _ (e ▸ lt : mass 1 z < n) h w rfl)

theorem existsLeast (c) (failure : ¬ AntisymmetricH) : ∃ a m t, Bad a m t ∧ Refined c t ∧ Cover m t := by
  apply Classical.byContradiction
  intro no
  apply failure
  apply intervalCriterion.mpr
  intro a m t i j e
  apply Classical.byContradiction
  intro d
  obtain ⟨_,_,_,b,v⟩ := minimum c (a := a) (m := m) (t := t) ⟨i,j,e,d⟩
  obtain ⟨_,_,_,b,v⟩ := refineLeast b v
  obtain ⟨_,k,h⟩ := raiseMiddle b v.1
  exact no ⟨_,_,_,k,v,h⟩

/-- The entire argument is needed to retain its own solvability. -/
def Rigid (x : Tm) := Sol x ∧ ∀ ⦃u⦄, Approx u x → Sol u → Twin u x

def Single (m t : Tm) :=
  ∃ C f x, Slot C ∧ t = C (ap f x) ∧ Twin m (C (ap f bot)) ∧ Rigid x

private theorem pairInv (s : Sol (ap f x)) (e : Twin (ap f x) (ap g y)) :
    Twin f g ∧ Twin x y := by
  cases e with
  | erase d => exact (d s).elim
  | app a b => exact ⟨a,b⟩

private theorem absInv (s : Sol (lam x)) (e : Twin (lam x) (lam y)) : Twin x y := by
  cases e with
  | erase d => exact (d s).elim
  | abs a => exact a

theorem Cover.single (h : Cover m t) (s : Sol m) : Single m t := by
  induction t generalizing m with
  | v i =>
    have e := h.below
    cases e with
    | erase d => exact (d s).elim
    | var => exact (h.proper (.var _)).elim
  | lam t ih =>
    have e := h.below
    cases e with
    | erase d => exact (d s).elim
    | @abs b _ e =>
      have k : Cover b t := by
        refine ⟨e,fun u => h.proper (.abs u),?_⟩
        intro z i j
        exact (h.tight (.abs i) (.abs j)).imp (absInv s) (absInv ((Shape.abs i).sol s))
      cases s with | under s =>
      obtain ⟨C,f,x,p,rfl,d,w⟩ := ih k s
      exact ⟨_,_,_,.abs p,rfl,.abs d,w⟩
  | ap g y ih ik =>
    have e := h.below
    cases e with
    | erase d => exact (d s).elim
    | @app f _ x _ i j =>
      have mid := Shape.app i (Shape.refl false x)
      rcases h.tight mid (.app (.refl _ _) j) with same|same
      · have fg := (pairInv s same).1
        have k : Cover x y := by
          refine ⟨j,fun e => h.proper (.app fg e),?_⟩
          intro z l r
          have u := Shape.app i l
          exact (h.tight u (.app (.refl _ _) r)).imp
            (fun d => (pairInv s d).2) (fun d => (pairInv (u.sol s) d).2)
        by_cases a : Sol x
        · obtain ⟨_,_,_,p,rfl,d,w⟩ := ik k a
          exact ⟨_,_,_,.right g p,rfl,.app fg d,w⟩
        have b : Sol y := Classical.byContradiction fun b => k.proper (.erase a (fun _ => b))
        exact ⟨id,g,y,.hole,rfl,.app fg (.erase a (fun _ => not_sol_bot)),b,
          fun _ e l => (k.tight (.erase a (by simp)) e).resolve_left (fun d => a (d.flip.sol l))⟩
      have xy := (pairInv (mid.sol s) same).2
      have k : Cover f g := by
        refine ⟨i,fun e => h.proper (.app e xy),?_⟩
        intro z l r
        have u := Shape.app l j
        exact (h.tight u (.app r (.refl _ _))).imp
          (fun d => (pairInv s d).1) (fun d => (pairInv (u.sol s) d).1)
      obtain ⟨_,_,_,p,rfl,d,w⟩ := ih k s.left
      exact ⟨_,_,_,.left p y,rfl,.app d xy,w⟩

/-- The occurrence and every node above it are solvable. -/
def Present (C : Tm → Tm) (x : Tm) := ¬ Twin (C bot) (C x)

theorem Present.live (p : Slot C) (h : Present C x) : Sol (C x) := by
  apply Classical.byContradiction
  intro d
  exact h (.erase (fun s => d ((p.approx (blank _)).sol s)) (fun _ => d))

theorem Present.shrink (p : Slot C) (h : Present C x) (e : mass c y < mass c x) :
    mass c (C y) < mass c (C x) := by
  have w := h.live p
  induction p with
  | hole => exact e
  | abs p i =>
    have d := i (fun b => h (.abs b)) (by cases w with | under u => exact u)
    rw [mass,mass,if_pos w]
    split <;> omega
  | left p t i =>
    have d := i (fun b => h (.app b (.refl _ _))) w.left
    rw [mass,mass,if_pos w]
    split <;> omega
  | @right F u p i =>
    have k : Present F x := fun b => h (.app (.refl _ _) b)
    have d := i k (k.live p)
    rw [mass,mass,if_pos w]
    split <;> omega

private theorem inSlot (p : Slot C) (e : Red x y) : Red (C x) (C y) := by
  induction p with
  | hole => exact e
  | abs _ i => exact i.lam
  | left _ _ i => exact i.apL
  | right _ _ i => exact i.apR

theorem Least.localSize (v : Least c (C x)) (h : Bad a m (C x)) (p : Slot C)
    (w : Present C x) (r : Red x y) : mass c x ≤ mass c y :=
  Nat.le_of_not_lt fun d => (Nat.not_lt_of_ge (v.noShrink h (inSlot p r))) (w.shrink p d)

theorem Least.argument (v : Least c (C x)) (h : Bad a (C bot) (C x)) (p : Slot C)
    (e : H x y) : mass c x ≤ mass c y := by
  have w : Present C x := fun q => h.different (h.equal.trans q.eqH.symm)
  have b : Bad a (C bot) (C y) :=
    ⟨h.first,p.approx (blank _),h.equal.trans (p.eqH e),h.different⟩
  exact Nat.le_of_not_lt fun d => (Nat.not_lt_of_ge (v b)) (w.shrink p d)

open Classical in
noncomputable def occurrences (k : Nat) : Tm → Nat
  | v i => if i = k then 1 else 0
  | lam b => if Sol (lam b) then occurrences (k+1) b else 0
  | ap f x => if Sol (ap f x) then occurrences k f + occurrences k x else 0

private theorem renBound (c) (t : Tm) (r) : mass c (ren r t) ≤ mass c t := by
  induction t generalizing r with
  | v => simp [ren,mass]
  | lam b i =>
    by_cases s : Sol (ren r (lam b))
    · have w := Sol.pullRen s
      rw [ren] at s ⊢
      rw [mass,mass,if_pos s,if_pos w]
      exact Nat.add_le_add_right (i _) _
    rw [massZero.mpr s]
    omega
  | ap f x i j =>
    by_cases s : Sol (ren r (ap f x))
    · have w := Sol.pullRen s
      rw [ren] at s ⊢
      rw [mass,mass,if_pos s,if_pos w]
      exact Nat.add_le_add_right (Nat.add_le_add (i _) (j _)) _
    rw [massZero.mpr s]
    omega

private theorem subBound {k n} {s : Env} (t : Tm)
    (b : ∀ i, mass c (s i) ≤ if i = k then n else 1) :
    mass c (sub s t) ≤ mass c t + occurrences k t * (n-1) := by
  induction t generalizing k s with
  | v i =>
    have e := b i
    by_cases h : i = k <;> simp [occurrences,sub,mass,h] at * <;> omega
  | lam x i =>
    by_cases a : Sol (sub s (lam x))
    · have w := Sol.pull a
      rw [sub] at a ⊢
      rw [mass,mass,occurrences,if_pos a,if_pos w,if_pos w]
      have d := i (s := up s) (k := k+1) (by
        intro j
        cases j with
        | zero => simp [up,push,mass]
        | succ j =>
          simp only [Nat.succ.injEq]
          exact Nat.le_trans (renBound c (s j) Nat.succ) (b j))
      omega
    rw [massZero.mpr a]
    omega
  | ap f x i j =>
    by_cases a : Sol (sub s (ap f x))
    · have w := Sol.pull a
      rw [sub] at a ⊢
      rw [mass,mass,occurrences,if_pos a,if_pos w,if_pos w,Nat.add_mul]
      have d := i b
      have c := j b
      omega
    rw [massZero.mpr a]
    omega

theorem supplyIdentity (b : Tm) : mass 0 (inst b ident) ≤ mass 0 b := by
  have u := subBound (c := 0) (s := push ident Tm.v) (k := 0) (n := 1) b (by
    intro i
    cases i with
    | zero => simp [push,ident,mass,show Sol (lam (v 0)) from sol_ident]
    | succ => exact Nat.le_refl _)
  simpa [inst] using u

/-- Every live redex must pay for deleting the application, binder
    and one variable. Only occurrences outside dead syntax count. -/
private theorem payment (live : Sol (ap (lam b) x))
    (grow : mass c (ap (lam b) x) ≤ mass c (inst b x)) (pos : 0 < c ∨ Sol x) :
    1 + c + c ≤ (occurrences 0 b - 1) * (mass c x - 1) := by
  have nz : 0 < c ∨ 0 < mass c x :=
    pos.imp_right fun hx => Nat.pos_of_ne_zero fun e => massZero.mp e hx
  rw [mass,if_pos live,mass,if_pos live.left] at grow
  have u := subBound (c := c) (s := push x Tm.v) (k := 0) (n := mass c x) b (by
    intro i
    cases i <;> simp [push,mass])
  unfold inst at grow
  cases e : occurrences 0 b with
  | zero => rw [e,Nat.zero_mul] at u; omega
  | succ k =>
    rw [e,Nat.succ_mul] at u
    rw [Nat.succ_sub_one]
    by_cases z : mass c x = 0
    · rw [z,Nat.zero_sub,Nat.mul_zero] at u
      omega
    omega

private theorem noGrowth (p : Slot C) (h : Present C x) (e : mass c y ≤ mass c x) :
    mass c (C y) ≤ mass c (C x) := by
  have w := h.live p
  induction p with
  | hole => exact e
  | abs p i =>
    have d := i (fun b => h (.abs b)) (by cases w with | under u => exact u)
    rw [mass,mass,if_pos w]
    split <;> omega
  | left p t i =>
    have d := i (fun b => h (.app b (.refl _ _))) w.left
    rw [mass,mass,if_pos w]
    split <;> omega
  | @right F u p i =>
    have k : Present F x := fun b => h (.app (.refl _ _) b)
    have d := i k (k.live p)
    rw [mass,mass,if_pos w]
    split <;> omega

/-- Even a reduct with the same weight must match all live syntax. -/
def Rises (c : Nat) (t : Tm) := ∀ ⦃u⦄, Red t u → mass c u ≤ mass c t → Twin t u

theorem Present.cancel (p : Slot C) (w : Present C x) (e : Twin (C x) (C y)) : Twin x y := by
  have l := w.live p
  induction p with
  | hole => exact e
  | abs p i =>
    have g := absInv l e
    cases l with | under d => exact i (fun k => w (.abs k)) g d
  | left p t i => exact i (fun k => w (.app k (.refl _ _))) (pairInv l e).1 l.left
  | @right G f p i =>
    have q : Present G x := fun k => w (.app (.refl _ _) k)
    exact i q (pairInv l e).2 (q.live p)

theorem Rises.localRise (h : Rises c (C x)) (p : Slot C) (w : Present C x) : Rises c x :=
  fun _ r d => w.cancel p (h (inSlot p r) (noGrowth p w d))

theorem Rises.redex (h : Rises c (ap (lam b) x)) (s : Sol (ap (lam b) x)) :
    Sol x ∧ 2 + c + c ≤ (occurrences 0 b - 1) * (mass c x - 1) := by
  have r := Red.beta b x
  have growth : mass c (ap (lam b) x) < mass c (inst b x) := by
    apply Nat.lt_of_not_ge
    intro d
    obtain ⟨n,y,q⟩ := completeExists (s.fwd r)
    have a : Complete (n+1) (ap (lam b) x) y := ⟨.next (.beta b x) q.1,q.2⟩
    have e := (a.transport q (forgetTwin (h r d)) s).1
    omega
  rw [mass,if_pos s,mass,if_pos s.left] at growth
  have u := subBound (c := c) (s := push x Tm.v) (k := 0) (n := mass c x) b (by
    intro i
    cases i <;> simp [push,mass])
  unfold inst at growth
  have nz : mass c x ≠ 0 := by
    intro e
    rw [e,Nat.zero_sub,Nat.mul_zero] at u
    omega
  refine ⟨Classical.byContradiction fun z => nz (massZero.mpr z),?_⟩
  cases e : occurrences 0 b with
  | zero => rw [e,Nat.zero_mul] at u; omega
  | succ k =>
    rw [e,Nat.succ_mul] at u
    rw [Nat.succ_sub_one]
    omega

theorem Rises.leaves (h : Rises 0 (ap (lam b) x)) (s : Sol (ap (lam b) x)) :
    2 ≤ occurrences 0 b ∧ 2 ≤ mass 0 x ∧ 5 ≤ occurrences 0 b + mass 0 x := by
  have e := (h.redex s).2
  have m : 2 ≤ occurrences 0 b := by
    apply Nat.le_of_not_lt
    intro j
    rw [show occurrences 0 b - 1 = 0 by omega,Nat.zero_mul] at e
    omega
  have q : 2 ≤ mass 0 x := by
    apply Nat.le_of_not_lt
    intro j
    rw [show mass 0 x - 1 = 0 by omega,Nat.mul_zero] at e
    omega
  refine ⟨m,q,Nat.le_of_not_lt fun l => ?_⟩
  rw [show mass 0 x = 2 by omega,show occurrences 0 b = 2 by omega] at e
  omega

theorem Refined.redex (v : Refined c (C (ap (lam b) x))) (h : Bad a m (C (ap (lam b) x)))
    (p : Slot C) (w : Present C (ap (lam b) x)) :
    Sol x ∧ 1 + c + c ≤ (occurrences 0 b - 1) * (mass c x - 1) := by
  have live : Sol (ap (lam b) x) := Present.live (C := id) .hole
    (fun d => w (p.twin d))
  have step := Red.beta b x
  have s : Sol x := by
    apply Classical.byContradiction
    intro dead
    have e : mass c (inst b x) ≤ mass c (ap (lam b) x) := by
      have u := subBound (c := c) (s := push x Tm.v) (k := 0) (n := 0) b (by
        intro i
        cases i with
        | zero => exact Nat.le_of_eq (massZero.mpr dead)
        | succ => exact Nat.le_refl _)
      rw [mass,if_pos live,mass,if_pos live.left]
      rw [Nat.zero_sub,Nat.mul_zero] at u
      unfold inst
      omega
    obtain ⟨_,_,_,_,k⟩ := h.reduct (inSlot p step)
    have q : mass 1 (ap (lam b) x) ≤ mass 1 (inst b x) := Nat.le_of_not_lt
      fun lt => (Nat.not_lt_of_ge (v.2 k (noGrowth p w e))) (w.shrink p lt)
    have t := payment live q (.inl (by decide))
    rw [massZero.mpr dead,Nat.zero_sub,Nat.mul_zero] at t
    omega
  exact ⟨s,payment live (v.1.localSize h p w step) (.inr s)⟩

/-- In the leaf minimum every live contraction duplicates a term
    which itself has at least two live variable leaves. -/
theorem Refined.copies (v : Refined 0 (C (ap (lam b) x))) (h : Bad a m (C (ap (lam b) x)))
    (p : Slot C) (w : Present C (ap (lam b) x)) :
    2 ≤ occurrences 0 b ∧ 2 ≤ mass 0 x := by
  have e := (v.redex h p w).2
  constructor
  · apply Nat.le_of_not_lt
    intro j
    rw [show occurrences 0 b - 1 = 0 by omega,Nat.zero_mul] at e
    omega
  apply Nat.le_of_not_lt
  intro j
  rw [show mass 0 x - 1 = 0 by omega,Nat.mul_zero] at e
  omega

/-- A failure of either direction of the two-event test forces a
    nonflat interval at a minimum top. The middle replaces a
    single argument by Ω. All variables in the hole keep their scope. -/
theorem critical (c : Nat) (forward : Bool) (failure : ¬ FixedOperator.Test forward) :
    ∃ a C f x, Slot C ∧ Rigid x ∧ Bad a (C (ap f bot)) (C (ap f x)) ∧
      Refined c (C (ap f x)) ∧ Support (C (ap f x)) (C (ap f x)) ∧
      (∀ y, H x y → mass c x ≤ mass c y) := by
  obtain ⟨a,m,t,b,v,k⟩ := existsLeast c (fun p => failure ((FixedOperator.criterion forward).mp p))
  obtain ⟨C,f,x,s,rfl,d,w⟩ := k.single b.live
  have h : Bad a (C (ap f bot)) (C (ap f x)) :=
    ⟨approxTrans b.first (forgetTwin d),s.approx (.app (.refl _ _) (blank _)),b.equal,
      fun g => b.different (g.trans d.eqH.symm)⟩
  exact ⟨_,_,_,_,s,w,h,v,v.1.support h,
    fun _ e => Least.argument (C := fun z => C (ap f z)) v.1 h (s.compose (.right f .hole)) e⟩

end RangeH.Marks.Clock.TwoEvent.Minimum
