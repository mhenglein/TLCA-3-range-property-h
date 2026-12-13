import extension.Spaced

/- The unrestricted image need not be a lattice. All inputs are closed
   untyped terms, and the ambient preorder is Frontier.Below. -/

namespace RangeH.Spaced
open Tm Guard Code Frontier

/-! ## One argument of offset -/

theorem allBottom {t} (h : Hnf t) (m) (hm : weight t ≤ m) :
    H (many bot m (sub (fun _ => bot) t)) bot := by
  induction h generalizing m with
  | @neu t g =>
    have z : H (sub (fun _ => bot) t) bot := by
      clear hm
      induction g with
      | var => exact .refl _
      | app _ ih => exact (H.app ih (.refl _)).trans (H.botApp _)
    exact (manyCongr z _ _).trans (manyBot bot m)
  | @abs b _ ih =>
    rw [weight] at hm
    cases m with
    | zero => omega
    | succ m =>
      have a := H.beta (sub (up (fun _ => bot)) b) bot
      have e : push bot (fun _ => bot) = (fun _ => bot) := by
        funext i; cases i <;> rfl
      rw [inst_up,e] at a
      exact (manyCongr a bot m).trans (ih m (by omega))

/-- Remove the final bottom of the shifted stream. In each aligned
    position at least one side has bottom. The third stream can therefore
    consist entirely of bottoms. -/
def Offset (x : Tm) (n : Nat) (a b : Tm) : Prop :=
  ∃ m, n ≤ m ∧ ∃ r, b = ap r bot ∧ Joint a r (many bot m x)

theorem jointMany {a b z} (j : Joint a b z) (k) :
    Joint (many bot k a) (many bot k b) (many bot k z) := by
  induction k generalizing a b z with
  | zero => exact j
  | succ _ ih => exact ih (.app j (.same _))

theorem Offset.next {x a b n} (o : Offset x n a b) (k) :
    Offset x (n+1) (half (k+1) a) (half (k+1) b) := by
  obtain ⟨m,hm,r,rfl,j⟩ := o
  refine ⟨m+2+k,by omega,many bot k (ap (ap r bot) (pad (k+1))),
    manySnoc _ _ _,?_⟩
  rw [manyAdd bot x (m+2) k,manySnoc bot (m+1),manySnoc bot m]
  exact jointMany (.app (.app j (.right not_sol_bot)) (.left not_sol_bot)) k

theorem Offset.step {x a b n} (o : Offset x n a b) (k) :
    Offset x (n+1) (probe k a) (probe k b) := by
  obtain ⟨m,hm,h⟩ := (o.next k).next k
  exact ⟨m,by omega,h⟩

open Machine in
theorem tapes (e : Listing) (x n) :
    Offset x n (inst (atDepth e n).tape x) (inst (atDepth e n).tape (ap x bot)) := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,x,rfl,.same _⟩
  | succ n ih =>
    rcases move e n with ⟨_,_,h⟩ | ⟨_,_,k,_,h⟩
    · rw [h,lowInst,lowInst]; exact ih.step 0
    · rw [h,highInst,highInst]; exact ih.step k

def Exclusive (p : Trail) := ∀ x, Closed x → Yes p x → ¬ Yes p (ap x bot)

theorem exclusive {e : Listing} (w : Machine e) : Exclusive w.trail := by
  intro x hx h g
  have l := (survives w.complete hx).mp h
  have r := (survives w.complete (show Closed (ap x bot) from ⟨hx,co⟩)).mp g
  obtain ⟨u,d,t⟩ := sol_iff_hnf.mp (show Sol x from l 0)
  let n := weight u
  obtain ⟨m,hm,y,hy,j⟩ := tapes e x n
  have a := (w.carryEq x n).sol (l n)
  have b := (w.carryEq (ap x bot) n).sol (r n)
  rw [hy] at b
  have z : Sol (many bot m x) := j.run .nil a b.left
  have dead := allBottom t m hm
  rw [Closed.fixed (d.bdd hx)] at dead
  exact not_sol_bot (dead.sol ((manyCongr d.eqH bot m).sol z))

theorem separated : ∃ p : Trail, p.Complete ∧ Exclusive p := by
  obtain ⟨w⟩ := compile (e := Code.enumeration) Code.enumProgram
  exact ⟨w.trail,w.complete,exclusive w⟩

end RangeH.Spaced


namespace RangeH.Spaced
open Tm Guard Code Frontier

/-! ## The exact ordered range -/

def pairTest (p : Trail) (x : Tm) := box (ap p.xi x) (ap p.xi (ap x bot))

noncomputable def value (p : Trail) (i : Fin 3) :=
  box (ap p.xi (bit (i = 1))) (ap p.xi (bit (i = 2)))

def witness (i : Fin 3) : Tm :=
  if i = 1 then ident else if i = 2 then pad 1 else bot

theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem witnessClosed (i) : Closed (witness i) := by
  rcases three i with rfl | rfl | rfl
  · exact co
  · exact ci
  · exact padClosed 1

theorem valueOrder (p : Trail) (i j : Fin 3) :
    Below (value p i) (value p j) ↔ i = 0 ∨ i = j := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := h.project
    have r := (bitCompare p (i = 1) (j = 1)).mp a
    have s := (bitCompare p (i = 2) (j = 2)).mp b
    omega
  · intro h
    exact Below.pair ((bitCompare p (i = 1) (j = 1)).mpr (by omega))
      ((bitCompare p (i = 2) (j = 2)).mpr (by omega))

theorem valueEq (p : Trail) (i j : Fin 3) : H (value p i) (value p j) ↔ i = j := by
  constructor
  · intro h
    have a := (valueOrder p i j).mp (.eq h)
    have b := (valueOrder p j i).mp (.eq h.symm)
    omega
  · rintro rfl; exact .refl _

variable {p : Trail} {f : Tm}

theorem labels (c : p.Complete) (s : Exclusive p) (i : Fin 3) :
    H (pairTest p (witness i)) (value p i) := by
  have no : ¬ Yes p bot := fun h => p.distinct h.symm
  have yes : Yes p ident := .refl _
  have shifted : Yes p (ap (pad 1) bot) := .app (.refl _) (padApp 0 bot)
  have a : Yes p (witness i) ↔ i = 1 := by
    rcases three i with rfl | rfl | rfl
    · exact iff_of_false no (by decide)
    · exact iff_of_true yes rfl
    · exact iff_of_false (fun h => s _ (padClosed 1) h shifted) (by decide)
  have b : Yes p (ap (witness i) bot) ↔ i = 2 := by
    rcases three i with rfl | rfl | rfl
    · have g : ¬ Yes p (ap bot bot) := by
        intro h
        exact no ((H.app (.refl _) (H.botApp bot).symm).trans h)
      exact iff_of_false g (by decide)
    · exact iff_of_false (s _ ci yes) (by decide)
    · exact iff_of_true shifted rfl
  exact boxCongr (encode c (witnessClosed i) _ a) (encode c (x := ap (witness i) bot) ⟨witnessClosed i,co⟩ _ b)

theorem cover (c : p.Complete) (s : Exclusive p) {x} (hx : Closed x) :
    ∃ i, H (pairTest p x) (value p i) := by
  have make (i : Fin 3) (l : Yes p x ↔ i = 1) (r : Yes p (ap x bot) ↔ i = 2) :
      H (pairTest p x) (value p i) :=
    boxCongr (encode c hx _ l) (encode c (x := ap x bot) ⟨hx,co⟩ _ r)
  by_cases a : Yes p x
  · exact ⟨1,make 1 (iff_of_true a rfl) (iff_of_false (s x hx a) (by decide))⟩
  by_cases b : Yes p (ap x bot)
  · exact ⟨2,make 2 (iff_of_false a (by decide)) (iff_of_true b rfl)⟩
  · exact ⟨0,make 0 (iff_of_false a (by decide)) (iff_of_false b (by decide))⟩

/-- The same function realizes all three labels, on the displayed inputs,
    and reduces to the displayed lambda construction. -/
structure Fork (p : Trail) (f : Tm) : Prop where
  closed : Closed f
  reduces : ∀ x, Red (ap f x) (pairTest p x)
  hits : ∀ i, H (ap f (witness i)) (value p i)
  covers : ∀ x, Closed x → ∃ i, H (ap f x) (value p i)

theorem fork : ∃ p : Trail, p.Complete ∧ Exclusive p ∧ ∃ f, Fork p f := by
  obtain ⟨p,c,s⟩ := separated
  have arg := C.arg (id : Tm → Tm)
  have z : C id (pairTest p) :=
    ((C.lit p.closedXi).app arg).duo ((C.lit p.closedXi).app (arg.app (C.lit co)))
  obtain ⟨f,h,r⟩ := z
  refine ⟨p,c,s,f,h,r,fun i => (r _).eqH.trans (labels c s i),?_⟩
  intro x hx
  obtain ⟨i,g⟩ := cover c s hx
  exact ⟨i,(r x).eqH.trans g⟩

theorem Fork.exactlyThree (r : Fork p f) : ExactRange f 3 :=
  ⟨r.closed,value p,fun i => ⟨_,witnessClosed i,r.hits i⟩,
    fun i j ne h => ne ((valueEq p i j).mp h),r.covers⟩

/-- Predicates on representatives. H is contained in Below, so the
    comparisons descend to H-classes. Quantifiers range over closed inputs. -/
def AntisymmetricImage (f : Tm) :=
  ∀ x y, Closed x → Closed y → Below (ap f x) (ap f y) →
    Below (ap f y) (ap f x) → H (ap f x) (ap f y)

def HasJoins (f : Tm) :=
  ∀ x y, Closed x → Closed y → ∃ j, Closed j ∧ ∀ z, Closed z →
    (Below (ap f j) (ap f z) ↔ Below (ap f x) (ap f z) ∧ Below (ap f y) (ap f z))

def HasMeets (f : Tm) :=
  ∀ x y, Closed x → Closed y → ∃ m, Closed m ∧ ∀ z, Closed z →
    (Below (ap f z) (ap f m) ↔ Below (ap f z) (ap f x) ∧ Below (ap f z) (ap f y))

def LatticeImage (f : Tm) := AntisymmetricImage f ∧ HasJoins f ∧ HasMeets f

def UniversalLattice := ∀ (f : Tm) (n : Nat), ExactRange f n → LatticeImage f

def NoUpper (f x y : Tm) :=
  ¬ ∃ z, Closed z ∧ Below (ap f x) (ap f z) ∧ Below (ap f y) (ap f z)

theorem compareValues {x y i j} (a : H x (value p i)) (b : H y (value p j)) :
    Below x y ↔ i = 0 ∨ i = j := by
  rw [← valueOrder p]
  exact ⟨fun h => .trans (.eq a.symm) (.trans h (.eq b)),
    fun h => .trans (.eq a) (.trans h (.eq b.symm))⟩

theorem Fork.antisymmetric (r : Fork p f) : AntisymmetricImage f := by
  intro x y hx hy h g
  obtain ⟨i,a⟩ := r.covers x hx
  obtain ⟨j,b⟩ := r.covers y hy
  have l := (compareValues a b).mp h
  have u := (compareValues b a).mp g
  exact a.trans (((valueEq p i j).mpr (by omega)).trans b.symm)

theorem Fork.meets (r : Fork p f) : HasMeets f := by
  intro x y hx hy
  obtain ⟨i,a⟩ := r.covers x hx
  obtain ⟨j,b⟩ := r.covers y hy
  refine ⟨_,witnessClosed (if i = j then i else 0),?_⟩
  intro z hz
  obtain ⟨k,d⟩ := r.covers z hz
  rw [compareValues d (r.hits _), compareValues d a, compareValues d b]
  split <;> omega

theorem Fork.noUpper (r : Fork p f) : NoUpper f ident (pad 1) := by
  rintro ⟨z,hz,h,g⟩
  obtain ⟨k,d⟩ := r.covers z hz
  have l := (compareValues (r.hits 1) d).mp h
  have u := (compareValues (r.hits 2) d).mp g
  omega

theorem counterexample : ∃ f, ExactRange f 3 ∧ AntisymmetricImage f ∧
    HasMeets f ∧ NoUpper f ident (pad 1) := by
  obtain ⟨_,_,_,f,r⟩ := fork
  exact ⟨f,r.exactlyThree,r.antisymmetric,r.meets,r.noUpper⟩

theorem notUniversalLattice : ¬ UniversalLattice := by
  obtain ⟨f,r,_,_,h⟩ := counterexample
  intro all
  obtain ⟨j,c,e⟩ := (all f 3 r).2.1 ident (pad 1) ci (padClosed 1)
  exact h ⟨j,c,(e j c).mp (.refl _)⟩

/-- This obstruction is sharp. An image with a pair lacking any common
    upper bound must contain at least three H-classes. -/
theorem sizeBound {n x y} (r : ExactRange f n) (hx : Closed x) (hy : Closed y)
    (h : NoUpper f x y) : 3 ≤ n := by
  obtain ⟨_,v,_,_,all⟩ := r
  obtain ⟨a,ha⟩ := all bot co
  obtain ⟨i,hi⟩ := all x hx
  obtain ⟨j,hj⟩ := all y hy
  have ai : a ≠ i := by
    rintro rfl
    exact h ⟨y,hy,.trans (.eq (hi.trans ha.symm)) ((leastOutput f).2 y hy),.refl _⟩
  have aj : a ≠ j := by
    rintro rfl
    exact h ⟨x,hx,.refl _,.trans (.eq (hj.trans ha.symm)) ((leastOutput f).2 x hx)⟩
  have ij : i ≠ j := by
    rintro rfl
    exact h ⟨y,hy,.eq (hi.trans hj.symm),.refl _⟩
  omega

/-! ## What equal arities guarantee

Here even the classifiers can vary by position. No spacing hypothesis
is needed. We use only the doubleton law with witnesses I and bottom. -/

theorem padSpine (args : List Tm) : Red (spine (pad args.length) args) ident := by
  induction args with
  | nil => exact .refl _
  | cons a l ih => exact ((padStep l.length a).spineArg l).trans ih

theorem closedSpine {x} (hx : Closed x) (args : List Tm) (h : ∀ a ∈ args, Closed a) :
    Closed (spine x args) := by
  induction args generalizing x with
  | nil => exact hx
  | cons a l ih =>
    exact ih (x := ap x a) ⟨hx,h a List.mem_cons_self⟩
      (fun z m => h z (List.mem_cons_of_mem _ m))

theorem codeSpine (args : List Tm) (h : ∀ a ∈ args, Closed a) {g : Tm → Tm} (c : C id g) :
    C id (fun x => spine (g x) args) := by
  induction args generalizing g with
  | nil => exact c
  | cons a l ih =>
    exact ih (fun z m => h z (List.mem_cons_of_mem _ m)) (c.app (C.lit (h a List.mem_cons_self)))

theorem sameArityTop {α : Type} (l : List α) (tests : α → Tm) (args : α → List Tm)
    (k : Nat) (d : ∀ i, Doubleton (tests i)) (closed : ∀ i a, a ∈ args i → Closed a)
    (lengths : ∀ i, (args i).length = k) :
    ∃ f, Closed f ∧ (∀ x, Red (ap f x)
      (tuple l (fun i => ap (tests i) (spine x (args i))))) ∧
      ∀ x, Closed x → Below (ap f x) (ap f (pad k)) := by
  have make : C id (fun x => tuple l (fun i => ap (tests i) (spine x (args i)))) :=
    assemble (v := fun x i => ap (tests i) (spine x (args i)))
      (fun i => (C.lit (d i).1).app (codeSpine _ (closed i) (C.arg id))) l
  obtain ⟨q,c,r⟩ := make
  refine ⟨q,c,r,fun x hx => .trans (.eq (r x).eqH) (.trans ?_ (.eq (r (pad k)).eqH.symm))⟩
  apply tupleBelow
  intro i
  have a := padSpine (args i)
  rw [lengths i] at a
  refine .trans ?_ (.eq (.app (.refl _) a.eqH.symm))
  rcases (d i).2.2 _ (closedSpine hx _ (closed i)) with h|h
  · exact .eq h
  · exact .trans (.eq h) (.app (.refl _) (.least _))


end RangeH.Spaced

#print axioms RangeH.Spaced.intercept
#print axioms RangeH.Spaced.Machine.complete
#print axioms RangeH.Spaced.compile
#print axioms RangeH.Spaced.allBottom
#print axioms RangeH.Spaced.tapes
#print axioms RangeH.Spaced.exclusive
#print axioms RangeH.Spaced.separated
#print axioms RangeH.Spaced.valueOrder
#print axioms RangeH.Spaced.valueEq
#print axioms RangeH.Spaced.fork
#print axioms RangeH.Spaced.Fork.exactlyThree
#print axioms RangeH.Spaced.Fork.antisymmetric
#print axioms RangeH.Spaced.Fork.meets
#print axioms RangeH.Spaced.Fork.noUpper
#print axioms RangeH.Spaced.counterexample
#print axioms RangeH.Spaced.notUniversalLattice
#print axioms RangeH.Spaced.sizeBound
#print axioms RangeH.Spaced.sameArityTop
