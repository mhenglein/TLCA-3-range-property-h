import RangeH

/- Working extension to the Lean verification of Andrew Polonsky’s solution of TLCA 3.
   See paper/FinitePatterns.tex for attribution, statements and scope. -/

/-! ## Convergence -/
/- Deterministic head convergence is preserved under
   merging compatible partial inputs, and so is Polonsky's positive answer. -/
namespace RangeH.Frontier
open Tm Guard Code

/-- If the two inputs both demand a subterm, the third must provide it.
    Where either input is unsolvable there is no constraint on the third. -/
inductive Joint : Tm → Tm → Tm → Prop where
  | var (i) : Joint (v i) (v i) (v i)
  | app {f g h x y z} : Joint f g h → Joint x y z → Joint (ap f x) (ap g y) (ap h z)
  | abs {x y z} : Joint x y z → Joint (lam x) (lam y) (lam z)
  | left {x y z} : (¬ Sol x) → Joint x y z
  | right {x y z} : (¬ Sol y) → Joint x y z

variable {x y z : Tm}

theorem Joint.same (t : Tm) : Joint t t t := by
  induction t with
  | v => exact .var _
  | lam _ h => exact .abs h
  | ap _ _ f a => exact .app f a

theorem Joint.rename (h : Joint x y z) (r) : Joint (ren r x) (ren r y) (ren r z) := by
  induction h generalizing r with
  | var => exact .var _
  | app _ _ f a => exact .app (f _) (a _)
  | abs _ b => exact .abs (b _)
  | left u => exact .left (fun v => u (Sol.pullRen v))
  | right u => exact .right (fun v => u (Sol.pullRen v))

theorem Joint.substAll (h : Joint x y z) {r s t : Env} (e : ∀ i, Joint (r i) (s i) (t i)) :
    Joint (sub r x) (sub s y) (sub t z) := by
  induction h generalizing r s t with
  | var i => exact e i
  | app _ _ f a => exact .app (f e) (a e)
  | abs _ b =>
    refine .abs (b (r := up r) (s := up s) (t := up t) ?_)
    intro i
    cases i with
    | zero => exact .var _
    | succ i => exact (e i).rename _
  | left u => exact .left (fun v => u (Sol.pull v))
  | right u => exact .right (fun v => u (Sol.pull v))

theorem Joint.plug {a b c} (h : Joint x y z) (k : Joint a b c) :
    Joint (inst x a) (inst y b) (inst z c) := by
  apply h.substAll
  intro i
  cases i with
  | zero => exact k
  | succ i => exact .var i

inductive Stacks : List Tm → List Tm → List Tm → Prop where
  | nil : Stacks [] [] []
  | cons {x y z xs ys zs} : Joint x y z → Stacks xs ys zs → Stacks (x::xs) (y::ys) (z::zs)

theorem Joint.run {xs ys zs} (h : Joint x y z) (k : Stacks xs ys zs)
    (a : Eval x xs) (b : Eval y ys) : Eval z zs := by
  induction a generalizing y z ys zs with
  | var i xs =>
    cases h with
    | var => exact .var _ _
    | left u => exact (u (.var _ _)).elim
    | right u => exact (u b.sol).elim
  | app a ih =>
    cases h with
    | left u => exact (u (Eval.app a).sol).elim
    | right u => exact (u b.sol).elim
    | app f v =>
      cases b with
      | app b => exact .app (ih f (.cons v k) b)
  | pop a ih =>
    cases h with
    | left u => exact (u (Eval.pop a).sol).elim
    | right u => exact (u b.sol).elim
    | abs f =>
      cases k with
      | cons v k =>
        cases b with
        | pop b => exact .pop (ih (f.plug v) k b)
  | under a ih =>
    cases h with
    | left u => exact (u (.under a)).elim
    | right u => exact (u b.sol).elim
    | abs f =>
      cases k
      cases b with
      | under b => exact .under (ih f .nil b)

def Yes (p : Trail) (x : Tm) := H (ap p.xi x) (ap p.xi ident)

/-- The reverse implication uses only completeness. No trace lemma is needed. -/
theorem survives {p : Trail} (c : p.Complete) (hx : Closed x) :
    Yes p x ↔ ∀ n, Sol (p.carry x n) := by
  constructor
  · intro e n
    apply Classical.byContradiction
    intro h
    exact p.distinct (e.symm.trans (p.merge ((H.toBot h).trans (p.botAt n).symm)))
  · intro a
    obtain ⟨n,h|h⟩ := c x hx
    · exact p.merge (h.trans (p.idAt n).symm)
    · exact (not_sol_bot (h.sol (a n))).elim

theorem jointYes {p : Trail} (c : p.Complete) (hx : Closed x) (hy : Closed y) (hz : Closed z)
    (j : Joint x y z) (a : Yes p x) (b : Yes p y) : Yes p z := by
  apply (survives c hz).mpr
  intro n
  have k : Joint (p.carry x n) (p.carry y n) (p.carry z n) := by
    induction n with
    | zero => exact j
    | succ n ih => exact .app (.same _) ih
  exact k.run .nil ((survives c hx).mp a n) ((survives c hy).mp b n)

end RangeH.Frontier

/-! ## Comparison -/
/- Finite comparison witnesses for the least compatible preorder with bottom. -/
namespace RangeH.Frontier
open Tm Guard Code

inductive Below : Tm → Tm → Prop where
  | eq {a b} : H a b → Below a b
  | least (a) : Below bot a
  | trans {a b c} : Below a b → Below b c → Below a c
  | app {f g x y} : Below f g → Below x y → Below (ap f x) (ap g y)
  | abs {a b} : Below a b → Below (lam a) (lam b)

variable {a b c d : Tm}

theorem Below.refl (a) : Below a a := .eq (.refl _)

theorem approxTrans (h : Approx a b) (k : Approx b c) : Approx a c := by
  induction h generalizing c with
  | var => exact k
  | erase n _ => exact .erase n (by simp)
  | abs f ih =>
    cases k with
    | abs g => exact .abs (ih g)
    | erase u _ => exact .erase (fun v => u ((Shape.abs f).sol v)) (by simp)
  | app f x ih ik =>
    cases k with
    | app g y => exact .app (ih g) (ik y)
    | erase u _ => exact .erase (fun v => u ((Shape.app f x).sol v)) (by simp)

theorem copyLeft (h : Approx a b) (r : Par a c) : ∃ d, Par b d ∧ Approx c d := by
  induction r generalizing b with
  | var => exact ⟨_,.refl _,h⟩
  | lam p ih =>
    cases h with
    | abs f =>
      obtain ⟨_,q,k⟩ := ih f
      exact ⟨_,.lam q,.abs k⟩
    | erase u _ => exact ⟨_,.refl _,.erase (fun v => u (v.back (Par.lam p).red)) (by simp)⟩
  | ap p q ih ik =>
    cases h with
    | app f x =>
      obtain ⟨_,s,k⟩ := ih f
      obtain ⟨_,t,l⟩ := ik x
      exact ⟨_,.ap s t,.app k l⟩
    | erase u _ => exact ⟨_,.refl _,.erase (fun v => u (v.back (Par.ap p q).red)) (by simp)⟩
  | @beta s t x y p q ih ik =>
    by_cases u : Sol (ap (lam s) x)
    · cases h with
      | erase v _ => exact (v u).elim
      | app f a =>
        cases f with
        | erase v _ => exact (v u.left).elim
        | abs f =>
          obtain ⟨_,s,k⟩ := ih f
          obtain ⟨_,t,l⟩ := ik a
          exact ⟨_,.beta s t,k.plug l⟩
    · exact ⟨_,.refl _,.erase (fun v => u (v.back (Par.beta p q).red)) (by simp)⟩

theorem copyRight (h : Approx a b) (r : Par b d) : ∃ c, Par a c ∧ Approx c d := by
  induction r generalizing a with
  | var => exact ⟨_,.refl _,h⟩
  | lam _ ih =>
    cases h with
    | abs f =>
      obtain ⟨_,q,k⟩ := ih f
      exact ⟨_,.lam q,.abs k⟩
    | erase u _ => exact ⟨_,.refl _,.erase u (by simp)⟩
  | ap _ _ ih ik =>
    cases h with
    | app f x =>
      obtain ⟨_,s,k⟩ := ih f
      obtain ⟨_,t,l⟩ := ik x
      exact ⟨_,.ap s t,.app k l⟩
    | erase u _ => exact ⟨_,.refl _,.erase u (by simp)⟩
  | beta _ _ ih ik =>
    cases h with
    | erase u _ => exact ⟨_,.refl _,.erase u (by simp)⟩
    | app f x =>
      cases f with
      | erase u _ => exact ⟨_,.refl _,.erase (fun v => u v.left) (by simp)⟩
      | abs f =>
        obtain ⟨_,s,k⟩ := ih f
        obtain ⟨_,t,l⟩ := ik x
        exact ⟨_,.beta s t,k.plug l⟩

theorem followLeft (h : Approx a b) (r : Red a c) : ∃ d, Red b d ∧ Approx c d := by
  induction r generalizing b with
  | refl => exact ⟨_,.refl _,h⟩
  | step p _ ih =>
    obtain ⟨_,q,k⟩ := copyLeft h p
    obtain ⟨_,s,l⟩ := ih k
    exact ⟨_,.step q s,l⟩

theorem followRight (h : Approx a b) (r : Red b d) : ∃ c, Red a c ∧ Approx c d := by
  induction r generalizing a with
  | refl => exact ⟨_,.refl _,h⟩
  | step p _ ih =>
    obtain ⟨_,q,k⟩ := copyRight h p
    obtain ⟨_,s,l⟩ := ih k
    exact ⟨_,.step q s,l⟩

def Directed (a b : Tm) := ∃ x y, Red a x ∧ Red b y ∧ Approx x y

theorem Below.directed (h : Below a b) : Directed a b := by
  induction h with
  | eq h =>
    obtain ⟨x,y,p,q,r⟩ := h.join
    refine ⟨x,y,p,q,?_⟩
    clear p q
    induction r with
    | var => exact .var _
    | app _ _ f x => exact .app f x
    | abs _ f => exact .abs f
    | erase u _ => exact .erase u (by simp)
  | least a => exact ⟨_,_,.refl _,.refl _,.erase not_sol_bot (by simp)⟩
  | trans _ _ h k =>
    obtain ⟨_,_,p,q,e⟩ := h
    obtain ⟨_,_,r,s,f⟩ := k
    obtain ⟨_,t,z⟩ := q.join r
    obtain ⟨_,u,g⟩ := followRight e t
    obtain ⟨_,v,j⟩ := followLeft f z
    exact ⟨_,_,p.trans u,s.trans v,approxTrans g j⟩
  | app _ _ h k =>
    obtain ⟨_,_,p,q,e⟩ := h
    obtain ⟨_,_,r,s,f⟩ := k
    exact ⟨_,_,p.ap r,q.ap s,.app e f⟩
  | abs _ h =>
    obtain ⟨_,_,p,q,e⟩ := h
    exact ⟨_,_,p.lam,q.lam,.abs e⟩

theorem Directed.below (h : Directed a b) : Below a b := by
  obtain ⟨_,_,p,q,e⟩ := h
  refine .trans (.eq p.eqH) (.trans ?_ (.eq q.eqH.symm))
  clear p q
  induction e with
  | var => exact .refl _
  | app _ _ f x => exact .app f x
  | abs _ f => exact .abs f
  | erase u _ => exact .trans (.eq (H.toBot u)) (.least _)

theorem Below.rename (h : Below a b) (r) : Below (ren r a) (ren r b) := by
  obtain ⟨_,_,p,q,e⟩ := h.directed
  exact Directed.below ⟨_,_,p.mapRen r,q.mapRen r,e.mapRen r⟩

theorem Below.pair (h : Below a b) (k : Below c d) : Below (box a c) (box b d) :=
  .abs (.app (.app (.refl _) (h.rename _)) (k.rename _))

theorem Below.project (h : Below (box a c) (box b d)) : Below a b ∧ Below c d :=
  ⟨.trans (.eq (projL _ _).eqH.symm) (.trans (.app h (.refl _)) (.eq (projL _ _).eqH)),
   .trans (.eq (projR _ _).eqH.symm) (.trans (.app h (.refl _)) (.eq (projR _ _).eqH))⟩

end RangeH.Frontier

/-! ## Strict -/
namespace RangeH.Frontier
open Guard Tm

theorem rawApprox {a b c d} (h : Approx (raw a b) (raw c d)) : Approx a c ∧ Approx b d := by
  cases h with
  | erase u _ => exact (u (.under (.app (.app (.var 0 _))))).elim
  | abs h =>
    cases h with
    | erase u _ => exact (u (.app (.app (.var 0 _)))).elim
    | app h q =>
      cases h with
      | erase u _ => exact (u (.app (.var 0 _))).elim
      | app _ r => exact ⟨r,q⟩

/-- Following the one live child of a finite witness always makes it smaller.
    It suffices to remember the current labels, with no lists of directions. -/
theorem impossible (p : Trail) (bound : Nat) (n : Nat) {s x y a b}
    (hs : Closed s) (hx : Closed x) (hy : Closed y)
    (state : H s (p.state n)) (ix : H x ident) (oy : H y bot)
    (r : Red (tree s x) a) (t : Red (tree s y) b)
    (e : Approx a b) (lt : depth a < bound) : False := by
  induction bound generalizing n s x y a b with
  | zero => omega
  | succ d ih =>
    have h := (treeSol s x).fwd r
    rcases viewTree hs hx r with ⟨f,u,rfl,ru⟩ | ⟨a₀,a₁,rfl,r₀,r₁⟩ <;>
      rcases viewTree hs hy t with ⟨g,v',rfl,tv⟩ | ⟨b₀,b₁,rfl,t₀,t₁⟩
    · cases e with
      | erase k _ => exact k h
      | app _ k =>
        exact not_sol_bot (oy.sol ((k.sol ((ix.symm.sol sol_ident).fwd ru)).back tv))
    · cases e with | erase k _ => exact k h
    · cases e with | erase k _ => exact k h
    · have step (i : Bool) (eq : p.bit n = i) {u v}
          (a' : Red (child s x i) u) (b' : Red (child s y i) v)
          (j : Approx u v) (l : depth u < d) : False := by
        subst i
        have k : H (act s (p.bit n)) (act (p.state n) (p.bit n)) :=
          .app (.app state (.refl _)) (.refl _)
        exact ih (n+1) (nextClosed hs _) (x := ap (act s (p.bit n)) x)
          (y := ap (act s (p.bit n)) y) ⟨actClosed hs _,hx⟩ ⟨actClosed hs _,hy⟩
          ((H.app (.app state (.refl _)) (.refl _)).trans (p.advance n))
          ((H.app k ix).trans (p.keep n)) ((H.app k oy).trans (p.kill n)) a' b' j l
      have pair := rawApprox e
      simp only [raw,depth] at lt
      cases hi : p.bit n with
      | false => exact step false hi r₀ t₀ pair.1 (by omega)
      | true => exact step true hi r₁ t₁ pair.2 (by omega)

theorem strict (p : Trail) : ¬ Below (ap p.xi ident) (ap p.xi bot) := by
  intro h
  obtain ⟨a,_,r,t,e⟩ := h.directed
  exact impossible p _ 0 p.closed ci co (.refl _) (.refl _) (.refl _) r t e
    (Nat.lt_succ_self (depth a))

end RangeH.Frontier

/-! ## Tuples -/
namespace RangeH.Frontier
open Tm (ap)
open Guard Code

variable {α : Type}

def tuple : List α → (α → Tm) → Tm
  | [], _ => ident
  | a::l, cells => box (cells a) (tuple l cells)

variable {l : List α} {u v w : α → Tm}

theorem tupleClosed (h : ∀ a, Closed (v a)) (l : List α) : Closed (tuple l v) := by
  induction l with
  | nil => exact ci
  | cons a _ ih => exact boxBdd (h a) ih

theorem tupleH (h : ∀ a, H (u a) (v a)) (l : List α) : H (tuple l u) (tuple l v) := by
  induction l with
  | nil => exact .refl _
  | cons a _ ih => exact boxCongr (h a) ih

theorem tupleBelow (h : ∀ a, Below (u a) (v a)) (l : List α) :
    Below (tuple l u) (tuple l v) := by
  induction l with
  | nil => exact .refl _
  | cons a _ ih => exact .pair (h a) ih

theorem tupleReflect (h : Below (tuple l u) (tuple l v)) {a} (ha : a ∈ l) : Below (u a) (v a) := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h.project.1
    · exact ih h.project.2 ha

theorem tupleJoint (h : ∀ a, Joint (u a) (v a) (w a)) (l : List α) :
    Joint (tuple l u) (tuple l v) (tuple l w) := by
  induction l with
  | nil => exact .same _
  | cons a l ih => exact .abs (.app (.app (.var 0) ((h a).rename _)) (ih.rename _))

theorem selector {a} (ha : a ∈ l) : C (tuple l) (fun v => v a) := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    have e := C.arg (tuple (b::l))
    change C (tuple (b::l)) (fun v => box (v b) (tuple l v)) at e
    rcases List.mem_cons.mp ha with rfl|ha
    · exact e.fst
    · exact e.snd.thenC (ih ha)

theorem assemble {ι : Type} {s : ι → Tm} {v : ι → α → Tm} (f : ∀ a, C s (fun i => v i a))
    (l : List α) : C s (fun i => tuple l (v i)) := by
  induction l with
  | nil => exact .lit ci
  | cons a l ih => exact (f a).duo ih

open Classical in
noncomputable def bit (b : Prop) := if b then ident else bot

theorem on {b : Prop} (h : b) : bit b = ident := by simp [bit,h]
theorem off {b : Prop} (h : ¬b) : bit b = bot := by simp [bit,h]

theorem bitClosed (b : Prop) : Closed (bit b) := by
  by_cases h : b
  · rw [on h]; exact ci
  · rw [off h]; exact co

theorem bitJoint {a b c : Prop} (h : a → b → c) : Joint (bit a) (bit b) (bit c) := by
  by_cases f : a
  · by_cases g : b
    · rw [on f,on g,on (h f g)]; exact .same _
    · rw [off g]; exact .right not_sol_bot
  · rw [off f]; exact .left not_sol_bot

theorem bitCompare (p : Trail) (a b : Prop) :
    Below (ap p.xi (bit a)) (ap p.xi (bit b)) ↔ (a → b) := by
  by_cases f : a
  · rw [on f]
    by_cases g : b
    · rw [on g]; exact ⟨fun _ _ => g, fun _ => .refl _⟩
    · rw [off g]; exact ⟨fun h => (strict p h).elim, fun h => (g (h f)).elim⟩
  · rw [off f]; exact ⟨fun _ a => (f a).elim,fun _ => .app (.refl _) (.least _)⟩

theorem encode {p : Trail} (c : p.Complete) {x : Tm} (h : Closed x) (d : Prop)
    (e : Yes p x ↔ d) : H (ap p.xi x) (ap p.xi (bit d)) := by
  by_cases hd : d
  · rw [on hd]; exact e.mpr hd
  · rw [off hd]; exact (p.exhaustive c h).resolve_left (fun a => hd (e.mp a))

end RangeH.Frontier

/-! ## Lattices -/
/- Ordered ranges in the theory H. All finite nonempty lattices are
   presented as finite join semilattices with a least element. -/
namespace RangeH.Frontier
open Tm (ap)
open Code

structure Table (α : Type) where
  all : List α
  full : ∀ a, a ∈ all
  le : α → α → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  anti : ∀ {a b}, le a b → le b a → a = b
  zero : α
  least : ∀ a, le zero a
  sup : α → α → α
  spec : ∀ a b c, le (sup a b) c ↔ le a c ∧ le b c

variable {α : Type}

def Realizes (t : Table α) (f : Tm) (v : α → Tm) : Prop :=
  Closed f ∧ (∀ a, Closed (v a)) ∧
  (∀ x, Closed x → ∃ a, H (ap f x) (v a)) ∧
  (∀ a, ∃ x, Closed x ∧ H (ap f x) (v a)) ∧
  (∀ a b, H (v a) (v b) ↔ a = b) ∧
  (∀ a b, Below (v a) (v b) ↔ t.le a b)

namespace Table
variable (t : Table α) (p : Trail)

noncomputable def row (r : α) := tuple t.all (fun a => bit (t.le r a))

theorem rowClosed (r : α) : Closed (t.row r) := tupleClosed (fun _ => bitClosed _) _

/- Ignore the bottom coordinate. The empty success set is represented
    by the bottom element, just like its principal ideal. -/
open Classical in
noncomputable def query (x : Tm) (r : α) :=
  if r = t.zero then ident else ap x (t.row r)

theorem queryClosed {x} (hx : Closed x) (r : α) : Closed (t.query x r) := by
  unfold query
  split
  · exact ci
  · exact ⟨hx,t.rowClosed _⟩

def Wins (x : Tm) (r : α) := Yes p (t.query x r)

theorem first (x) : t.Wins p x t.zero := by
  unfold Wins query Yes
  rw [if_pos rfl]
  exact .refl _

/-- Success is closed downwards and under binary joins in a single step. -/
theorem combine (c : p.Complete) {x} (hx : Closed x) {r s d}
    (h : t.le d (t.sup r s)) (a : t.Wins p x r) (b : t.Wins p x s) :
    t.Wins p x d := by
  have down {u w} (e : t.le w u) (f : t.Wins p x u) : t.Wins p x w := by
    by_cases hw : w = t.zero
    · subst w; exact t.first p _
    have hu : u ≠ t.zero := by
      intro eu
      rw [eu] at e
      exact hw (t.anti e (t.least _))
    refine jointYes c (t.queryClosed hx u) (t.queryClosed hx u) (t.queryClosed hx w) ?_ f f
    simp only [query,if_neg hw,if_neg hu]
    exact .app (.same _) (tupleJoint (fun _ => bitJoint (fun i _ => t.trans e i)) _)
  by_cases hd : d = t.zero
  · subst d; exact t.first p _
  by_cases hr : r = t.zero
  · subst r
    exact down (t.trans h ((t.spec _ _ _).mpr ⟨t.least s,t.refl s⟩)) b
  by_cases hs : s = t.zero
  · subst s
    exact down (t.trans h ((t.spec _ _ _).mpr ⟨t.refl r,t.least r⟩)) a
  refine jointYes c (t.queryClosed hx r) (t.queryClosed hx s) (t.queryClosed hx d) ?_ a b
  simp only [query,if_neg hr,if_neg hs,if_neg hd]
  exact .app (.same _) (tupleJoint
    (fun i => bitJoint (fun e g => t.trans h ((t.spec r s i).mpr ⟨e,g⟩))) _)

theorem principal (c : p.Complete) {x} (hx : Closed x) :
    ∃ a, ∀ r, t.Wins p x r ↔ t.le r a := by
  have upper (l : List α) :
      ∃ a, t.Wins p x a ∧ ∀ r, r ∈ l → t.Wins p x r → t.le r a := by
    induction l with
    | nil => exact ⟨_,t.first p x,fun r hr => by cases hr⟩
    | cons b l ih =>
      obtain ⟨a,e,u⟩ := ih
      by_cases v : t.Wins p x b
      · have j := (t.spec a b _).mp (t.refl _)
        refine ⟨t.sup a b,t.combine p c hx (t.refl _) e v,?_⟩
        intro r hr w
        rcases List.mem_cons.mp hr with rfl|k
        · exact j.2
        · exact t.trans (u r k w) j.1
      · refine ⟨a,e,?_⟩
        intro r hr w
        rcases List.mem_cons.mp hr with rfl|k
        · exact (v w).elim
        · exact u r k w
  obtain ⟨a,e,u⟩ := upper t.all
  exact ⟨a,fun r => ⟨u r (t.full r),fun h =>
    t.combine p c hx (t.trans h ((t.spec a a _).mp (t.refl _)).1) e e⟩⟩

noncomputable def label (a : α) := tuple t.all (fun r => ap p.xi (bit (t.le r a)))
noncomputable def output (x : Tm) := tuple t.all (fun r => ap p.xi (t.query x r))

theorem labels (a b) : Below (t.label p a) (t.label p b) ↔ t.le a b := by
  constructor
  · intro h
    have k := tupleReflect (l := t.all) (u := fun r => ap p.xi (bit (t.le r a)))
      (v := fun r => ap p.xi (bit (t.le r b))) h (t.full a)
    exact (bitCompare p _ _).mp k (t.refl _)
  · intro h
    exact tupleBelow (fun r => (bitCompare p _ _).mpr (fun e => t.trans e h)) _

theorem unique (a b) : H (t.label p a) (t.label p b) ↔ a = b := by
  constructor
  · intro h
    exact t.anti ((t.labels p a b).mp (.eq h)) ((t.labels p b a).mp (.eq h.symm))
  · intro h; subst b; exact .refl _

theorem hit (a : α) : ∃ x, Closed x ∧ H (t.output p x) (t.label p a) := by
  obtain ⟨x,hx,f⟩ := selector (t.full a)
  refine ⟨x,hx,tupleH (u := fun r => ap p.xi (t.query x r))
    (v := fun r => ap p.xi (bit (t.le r a))) ?_ _⟩
  intro r
  apply H.app (.refl _)
  unfold query
  split
  · subst r; rw [on (t.least a)]; exact .refl _
  · exact (f (fun i => bit (t.le r i))).eqH

theorem program : C id (t.output p) := by
  refine assemble (s := id) (v := fun x r => ap p.xi (t.query x r)) ?_ _
  intro r
  apply (C.lit p.closedXi).app
  by_cases e : r = t.zero
  · simp only [query,if_pos e]; exact .lit ci
  · simp only [query,if_neg e]; exact (C.arg id).app (.lit (t.rowClosed r))

theorem allRanges (c : p.Complete) : ∃ f, Realizes t f (t.label p) := by
  obtain ⟨f,hf,k⟩ := t.program p
  refine ⟨f,hf,fun a => tupleClosed (v := fun r => ap p.xi (bit (t.le r a)))
    (fun _ => ⟨p.closedXi,bitClosed _⟩) _,?_,?_,t.unique p,t.labels p⟩
  · intro x hx
    obtain ⟨a,h⟩ := t.principal p c hx
    exact ⟨a,(k x).eqH.trans (tupleH (fun r => encode c (t.queryClosed hx r) _ (h r)) _)⟩
  · intro a
    obtain ⟨x,hx,h⟩ := t.hit p a
    exact ⟨x,hx,(k x).eqH.trans h⟩

end Table

/-- Every finite nonempty lattice occurs as the exact ordered range of
    one closed untyped lambda term in H. No new equations are imposed. -/
theorem everyFiniteLattice (t : Table α) : ∃ f v, Realizes t f v := by
  obtain ⟨p,c,_⟩ := concreteTrail
  obtain ⟨f,r⟩ := t.allRanges p c
  exact ⟨f,_,r⟩

end RangeH.Frontier

/-! ## Diamond -/
namespace RangeH.Frontier

/-- The five-element nondistributive diamond M₃. -/
inductive M3
  | low | a | b | c | high
  deriving DecidableEq

namespace M3

def le (x y : M3) := x = low ∨ x = y ∨ y = high
instance (x y : M3) : Decidable (le x y) := by unfold le; infer_instance

def join (x y : M3) := if x = low then y else if y = low ∨ x = y then x else high
def meet (x y : M3) := if x = high then y else if y = high ∨ x = y then x else low

def diamond : Table M3 where
  all := [low,a,b,c,high]
  full x := by cases x <;> decide
  le := le
  refl _ := Or.inr (Or.inl rfl)
  trans := by
    intro x y z h k
    rcases h with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact k
    · rcases k with h|h|h
      · cases h
      · exact Or.inr (Or.inr h.symm)
      · exact Or.inr (Or.inr h)
  anti := by
    intro x y h k
    rcases h with h|h|h <;> rcases k with k|k|k <;> simp_all
  zero := low
  least _ := Or.inl rfl
  sup := join
  spec := by
    intro x y z
    unfold join le
    split
    · simp_all
    · split
      · rename_i h
        rcases h with h|h <;> simp_all
      · cases x <;> cases y <;> cases z <;> simp_all

theorem isMeet (x y z : M3) : le z (meet x y) ↔ le z x ∧ le z y := by
  cases x <;> cases y <;> cases z <;> decide

theorem nondistributive :
    meet a (join b c) ≠ join (meet a b) (meet a c) := by decide

theorem exactDiamond : ∃ f v, Realizes diamond f v := everyFiniteLattice diamond

end M3

/-- Every represented range has a least value, with no assumption that
    its induced preorder is antisymmetric or that the range is finite. -/
theorem leastOutput (f : Tm) : Closed bot ∧ ∀ x, Closed x → Below (Tm.ap f bot) (Tm.ap f x) :=
  ⟨co,fun _ _ => .app (.refl _) (.least _)⟩

end RangeH.Frontier

/-! ## Samples -/
/- A finite set of applications to arbitrary closed rows. No restriction
   to rows made of I and Ω in this module. -/
namespace RangeH.Frontier
open Tm (ap)
open Guard Code

variable {α : Type} {p : Trail} {r : α → Tm} {A B : α → Prop}

def Pattern (p : Trail) (r : α → Tm) (A : α → Prop) :=
  ∃ x, Closed x ∧ ∀ i, Yes p (ap x (r i)) ↔ A i

def BooleanTest (r : α → Tm) (A : α → Prop) :=
  ∃ x, Closed x ∧ ∀ i, H (ap x (r i)) (bit (A i))

theorem prefixProgram (p : Trail) (n : Nat) :
    ∃ t, Closed t ∧ ∀ y, H (ap t y) (p.carry y n) := by
  have st (i) : ∃ s, Closed s ∧ H s (p.state i) := by
    induction i with
    | zero => exact ⟨_,p.closed,.refl _⟩
    | succ i ih =>
      obtain ⟨s,h,e⟩ := ih
      exact ⟨_,nextClosed h (p.bit i),
        (H.app (.app e (.refl _)) (.refl _)).trans (p.advance i)⟩
  induction n with
  | zero => exact ⟨_,ci,fun _ => H.beta (Tm.v 0) _⟩
  | succ n ih =>
    obtain ⟨s,hs,e⟩ := st n
    obtain ⟨t,ht,f⟩ := ih
    obtain ⟨z,hz,g⟩ := (C.lit (actClosed hs (p.bit n))).app ((C.lit ht).app (C.arg id))
    exact ⟨z,hz,fun y => (g y).eqH.trans (.app (.app (.app e (.refl _)) (.refl _)) (f y))⟩

theorem stableAnswer (c : p.Complete) {x : Tm} (hx : Closed x) :
    ∃ n, ∀ m, n ≤ m → H (p.carry x m) (bit (Yes p x)) := by
  obtain ⟨n,h⟩ := c x hx
  refine ⟨n,fun m hm => ?_⟩
  induction hm with
  | refl =>
    rcases h with h|h
    · have y : Yes p x := p.merge (h.trans (p.idAt n).symm)
      rw [on y]; exact h
    · have y : ¬ Yes p x := fun z => p.distinct (z.symm.trans
        (p.merge (h.trans (p.botAt n).symm)))
      rw [off y]; exact h
  | @step m _ ih =>
    by_cases e : Yes p x
    · rw [on e] at ih ⊢
      exact (H.app (.refl _) ih).trans (p.keep m)
    · rw [off e] at ih ⊢
      exact (H.app (.refl _) ih).trans (p.kill m)

theorem uniformAnswer (c : p.Complete) (l : List α) (y : α → Tm) (hy : ∀ i, Closed (y i)) :
    ∃ n, ∀ m, n ≤ m → ∀ i, i ∈ l → H (p.carry (y i) m) (bit (Yes p (y i))) := by
  induction l with
  | nil => exact ⟨0,fun _ _ _ h => by cases h⟩
  | cons a l ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨j,k⟩ := stableAnswer c (hy a)
    refine ⟨max n j,?_⟩
    intro m hm i hi
    rcases List.mem_cons.mp hi with rfl|g
    · exact k m (by omega)
    · exact h m (by omega) i g

theorem fromTest (p : Trail) (f : BooleanTest r A) : Pattern p r A := by
  obtain ⟨t,ht,e⟩ := f
  refine ⟨t,ht,fun i => ?_⟩
  have h := e i
  by_cases v : A i
  · rw [on v] at h
    exact ⟨fun _ => v,fun _ => .app (.refl _) h⟩
  · rw [off v] at h
    exact ⟨fun k => (p.distinct (k.symm.trans (.app (.refl _) h))).elim,fun w => (v w).elim⟩

/-- On a finite sample a single closed term computes the labels I or Ω.
    The bound is required only on this sample. -/
theorem finiteSample (c : p.Complete) (l : List α) (full : ∀ i, i ∈ l)
    (hr : ∀ i, Closed (r i)) : Pattern p r A ↔ BooleanTest r A := by
  refine ⟨?_,fromTest p⟩
  rintro ⟨x,hx,h⟩
  obtain ⟨n,k⟩ := uniformAnswer c l (fun i => ap x (r i)) (fun i => ⟨hx,hr i⟩)
  obtain ⟨t,ht,e⟩ := prefixProgram p n
  obtain ⟨z,hz,g⟩ := (C.lit ht).app ((C.lit hx).app (C.arg id))
  refine ⟨z,hz,fun i => ?_⟩
  rw [← propext (h i)]
  exact (g (r i)).eqH.trans ((e _).trans (k n (Nat.le_refl _) i (full i)))

theorem bitAnd (a b : Prop) : H (ap (bit a) (bit b)) (bit (a ∧ b)) := by
  by_cases h : a
  · rw [on h,show (a ∧ b) = b from propext (and_iff_right h)]
    exact H.beta (Tm.v 0) _
  · rw [off h,off (show ¬(a ∧ b) from fun x => h x.1)]
    exact H.botApp _

theorem BooleanTest.inter (f : BooleanTest r A) (g : BooleanTest r B) :
    BooleanTest r (fun i => A i ∧ B i) := by
  obtain ⟨x,hx,e⟩ := f
  obtain ⟨y,hy,d⟩ := g
  obtain ⟨z,hz,k⟩ := ((C.lit hx).app (C.arg id)).app ((C.lit hy).app (C.arg id))
  exact ⟨z,hz,fun i => (k (r i)).eqH.trans ((H.app (e i) (d i)).trans (bitAnd _ _))⟩

theorem BooleanTest.fixedBit (r : α → Tm) (d : Prop) : BooleanTest r (fun _ => d) := by
  obtain ⟨x,h,f⟩ := C.lit (u := r) (bitClosed d)
  exact ⟨x,h,fun i => (f i).eqH⟩

def IntersectionFamily (F : (α → Prop) → Prop) : Prop :=
  F (fun _ => False) ∧ F (fun _ => True) ∧
  ∀ A B, F A → F B → F (fun i => A i ∧ B i)

theorem necessary (c : p.Complete) (l : List α) (full : ∀ i, i ∈ l)
    (hr : ∀ i, Closed (r i)) : IntersectionFamily (Pattern p r) := by
  have k := fun {A} => finiteSample (A := A) c l full hr
  exact ⟨fromTest p (.fixedBit _ _),fromTest p (.fixedBit _ _),
    fun _ _ a b => fromTest p ((k.mp a).inter (k.mp b))⟩

end RangeH.Frontier

/-! ## Classification -/
/- Exact classification of finite labelled success patterns of Ξ(X Rᵢ). -/
namespace RangeH.Frontier
open Tm (ap)
variable {α : Type} {F : (α → Prop) → Prop} {p : Trail}

theorem powers (l : List α) :
    ∃ K : List (α → Prop), ∀ A : α → Prop, ∃ B ∈ K, ∀ i ∈ l, B i ↔ A i := by
  induction l with
  | nil => exact ⟨[fun _ => False],fun _ => ⟨_,List.mem_cons_self,fun _ h => by cases h⟩⟩
  | cons a l ih =>
    obtain ⟨K,f⟩ := ih
    let plus := fun (B : α → Prop) i => i = a ∨ B i
    let minus := fun (B : α → Prop) i => i ≠ a ∧ B i
    refine ⟨K.map plus ++ K.map minus,fun A => ?_⟩
    obtain ⟨B,h,e⟩ := f A
    by_cases v : A a
    · refine ⟨plus B,List.mem_append.mpr (.inl (List.mem_map_of_mem h)),?_⟩
      intro i k
      by_cases j : i = a
      · subst i; simp [plus,v]
      · simpa [plus,j] using e i ((List.mem_cons.mp k).resolve_left j)
    · refine ⟨minus B,List.mem_append.mpr (.inr (List.mem_map_of_mem h)),?_⟩
      intro i k
      by_cases j : i = a
      · subst i; simp [minus,v]
      · simpa [minus,j] using e i ((List.mem_cons.mp k).resolve_left j)

theorem enumerateFamily (F : (α → Prop) → Prop) (l : List α) (full : ∀ i, i ∈ l) :
    ∃ K : List (α → Prop), ∀ A, A ∈ K ↔ F A := by
  classical
  obtain ⟨K,h⟩ := powers l
  refine ⟨K.filter (fun B => decide (F B)),fun A => ?_⟩
  obtain ⟨B,b,e⟩ := h A
  have eq : B = A := funext fun i => propext (e i (full i))
  subst B
  simp [b]

def intersection (K : List (α → Prop)) (A : α → Prop) (i : α) :=
  ∀ B ∈ K, (∀ j, A j → B j) → B i

theorem closedIntersection (h : IntersectionFamily F)
    (K : List (α → Prop)) (A : α → Prop) (f : ∀ B ∈ K, F B) : F (intersection K A) := by
  induction K with
  | nil =>
    have e : intersection [] A = (fun _ => True) := by funext i; simp [intersection]
    rw [e]; exact h.2.1
  | cons B K ih =>
    have t := ih (fun D d => f D (List.mem_cons_of_mem _ d))
    by_cases s : ∀ j, A j → B j
    · have e : intersection (B::K) A = (fun i => B i ∧ intersection K A i) := by
        funext i
        apply propext
        constructor
        · intro q
          exact ⟨q B List.mem_cons_self s,fun D m => q D (List.mem_cons_of_mem _ m)⟩
        · rintro ⟨b,q⟩ D d k
          rcases List.mem_cons.mp d with rfl|w
          · exact b
          · exact q D w k
      rw [e]; exact h.2.2 _ _ (f _ List.mem_cons_self) t
    · have e : intersection (B::K) A = intersection K A := by
        funext i
        simp [intersection,s]
      rw [e]; exact t

noncomputable def row (K : List (α → Prop)) (i : α) := tuple K (fun B => bit (B i))

theorem rowClosed (K : List (α → Prop)) (i : α) : Closed (row K i) :=
  tupleClosed (fun _ => bitClosed _) _

/-- With I/Ω table entries, every nonempty success set equals the
    intersection of all columns that contain it. -/
theorem exactIntersection (c : p.Complete) (l : List α) (full : ∀ i, i ∈ l)
    {K : List (α → Prop)} {A : α → Prop} (h : Pattern p (row K) A) (a : α) (ha : A a) :
    A = intersection K A := by
  obtain ⟨x,hx,w⟩ := h
  let test (q : (α → Prop) → Prop) := ap x (tuple K (fun B => bit (q B)))
  have cl (q) : Closed (test q) := ⟨hx,tupleClosed (fun _ => bitClosed _) _⟩
  have combine (q r s) (hq : Yes p (test q)) (hr : Yes p (test r))
      (k : ∀ B, q B → r B → s B) : Yes p (test s) :=
    jointYes c (cl q) (cl r) (cl s)
      (.app (.same _) (tupleJoint (fun B => bitJoint (k B)) K)) hq hr
  let keep (v : List α) (B : α → Prop) := B a ∧ ∀ i ∈ v, A i → B i
  have good (v : List α) : Yes p (test (keep v)) := by
    induction v with
    | nil =>
      have e : keep [] = (fun B => B a) := by funext B; simp [keep]
      rw [e]; exact (w a).mpr ha
    | cons i v ih =>
      by_cases hi : A i
      · refine combine (keep v) (fun B => B i) _ ih ((w i).mpr hi) ?_
        intro B b bi
        simpa [keep,hi] using (show B a ∧ B i ∧ ∀ j ∈ v, A j → B j from ⟨b.1,bi,b.2⟩)
      · have e : keep (i::v) = keep v := by funext B; simp [keep,hi]
        rw [e]; exact ih
  funext i
  apply propext
  refine ⟨fun ai _ _ k => k i ai,fun g => (w i).mp ?_⟩
  have k : Joint (test (keep l)) (test (keep l)) (ap x (row K i)) := by
    apply Joint.app (.same _)
    suffices u : ∀ v : List (α → Prop), (∀ B ∈ v, B ∈ K) →
        Joint (tuple v (fun B => bit (keep l B))) (tuple v (fun B => bit (keep l B)))
          (tuple v (fun B => bit (B i))) from u K (fun _ h => h)
    intro v
    induction v with
    | nil => intro _; exact .same _
    | cons B v ih =>
      intro u
      have b := bitJoint (a := keep l B) (b := keep l B) (c := B i)
        (fun e _ => g B (u B List.mem_cons_self) (fun j => e.2 j (full j)))
      exact .abs (.app (.app (.var 0) (b.rename _))
        ((ih (fun D h => u D (List.mem_cons_of_mem _ h))).rename _))
  exact jointYes c (cl _) (cl _) ⟨hx,rowClosed _ _⟩ k (good l) (good l)

/-- The same fixed classifier works for every finite index set and every
    family of labelled outcomes. The rows, but not the classifier, vary. -/
theorem classify (c : p.Complete) (l : List α) (full : ∀ i, i ∈ l) (F : (α → Prop) → Prop) :
    (∃ r : α → Tm, (∀ i, Closed (r i)) ∧ ∀ A, Pattern p r A ↔ F A) ↔
      IntersectionFamily F := by
  constructor
  · rintro ⟨r,hr,k⟩
    have e : Pattern p r = F := funext (fun A => propext (k A))
    rw [← e]; exact necessary c l full hr
  · intro hf
    obtain ⟨K,f⟩ := enumerateFamily F l full
    refine ⟨row K,rowClosed _,fun A => ⟨fun h => ?_,fun a => ?_⟩⟩
    · by_cases e : ∃ i, A i
      · obtain ⟨i,hi⟩ := e
        rw [exactIntersection c l full h i hi]
        exact closedIntersection hf _ _ (fun B b => (f B).mp b)
      · have z : A = (fun _ => False) := funext (fun i =>
          propext ⟨fun a => e ⟨i,a⟩,False.elim⟩)
        rw [z]; exact hf.1
    · obtain ⟨t,ht,k⟩ := selector ((f A).mpr a)
      exact fromTest p ⟨t,ht,fun i => (k (fun B => bit (B i))).eqH⟩

end RangeH.Frontier

/-! ## Exact -/
namespace RangeH.Frontier

open Tm (ap)
open Code

variable {α : Type} {p : Trail} {r : α → Tm} {l : List α}

noncomputable def vector (p : Trail) (l : List α) (A : α → Prop) :=
  tuple l (fun i => ap p.xi (bit (A i)))

def sample (p : Trail) (l : List α) (r : α → Tm) (x : Tm) :=
  tuple l (fun i => ap p.xi (ap x (r i)))

theorem vectorOrder (p : Trail) (full : ∀ i, i ∈ l) (A B : α → Prop) :
    Below (vector p l A) (vector p l B) ↔ ∀ i, A i → B i := by
  constructor
  · intro h i
    exact (bitCompare p _ _).mp (tupleReflect
      (u := fun j => ap p.xi (bit (A j))) (v := fun j => ap p.xi (bit (B j))) h (full i))
  · intro h
    exact tupleBelow (fun i => (bitCompare p _ _).mpr (h i)) _

theorem vectorH (p : Trail) (full : ∀ i, i ∈ l) (A B : α → Prop) :
    H (vector p l A) (vector p l B) ↔ A = B := by
  constructor
  · intro h
    exact funext fun i => propext ⟨(vectorOrder p full A B).mp (.eq h) i,
      (vectorOrder p full B A).mp (.eq h.symm) i⟩
  · intro h; subst B; exact .refl _

theorem exactSample (c : p.Complete) (full : ∀ i, i ∈ l) (hr : ∀ i, Closed (r i)) :
    ∃ f, Closed f ∧ (∀ x, Red (ap f x) (sample p l r x)) ∧
      (∀ x, Closed x → ∃ A, H (ap f x) (vector p l A)) ∧
      ∀ A, (∃ x, Closed x ∧ H (ap f x) (vector p l A)) ↔ Pattern p r A := by
  obtain ⟨f,hf,h⟩ := assemble (s := id) (v := fun x i => ap p.xi (ap x (r i)))
    (fun i => (C.lit p.closedXi).app ((C.arg id).app (C.lit (hr i)))) l
  have actual (x) (hx : Closed x) : H (ap f x) (vector p l (fun i => Yes p (ap x (r i)))) :=
    (h x).eqH.trans (tupleH (fun i => encode (x := ap x (r i)) c ⟨hx,hr i⟩ _ Iff.rfl) _)
  refine ⟨f,hf,h,fun x hx => ⟨_,actual x hx⟩,fun A => ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,k⟩
    have e := (vectorH p full _ _).mp ((actual x hx).symm.trans k)
    exact ⟨x,hx,fun i => Iff.of_eq (congrFun e i)⟩
  · rintro ⟨x,hx,k⟩
    exact ⟨x,hx,(h x).eqH.trans
      (tupleH (fun i => encode (x := ap x (r i)) c ⟨hx,hr i⟩ _ (k i)) _)⟩

/-- A single fixed Polonsky classifier suffices for the entire classification.
    No term, trail or oracle is needed as an external premise. -/
theorem finitePatterns :
    ∃ p : Trail, p.Complete ∧ Doubleton p.xi ∧ Worked p.xi ∧
      ∀ (α : Type) (l : List α), (∀ i, i ∈ l) →
        ∀ F : (α → Prop) → Prop,
        (∃ r : α → Tm, (∀ i, Closed (r i)) ∧ ∀ A, Pattern p r A ↔ F A) ↔
          IntersectionFamily F := by
  obtain ⟨p,c,w⟩ := concreteTrail
  exact ⟨p,c,p.doubleton c,w,fun _ l full F => classify c l full F⟩

end RangeH.Frontier

/-! ## Bridge -/
namespace RangeH.Frontier
open Tm (ap)
variable {α : Type} (t : Table α)

/-- A finite join-semilattice with bottom has a meet for every pair.
    The proof takes the join of all common lower bounds. -/
theorem Table.hasMeet (a b : α) :
    ∃ m, ∀ z, t.le z m ↔ t.le z a ∧ t.le z b := by
  have aux (l : List α) : ∃ m, t.le m a ∧ t.le m b ∧
      ∀ z ∈ l, t.le z a → t.le z b → t.le z m := by
    induction l with
    | nil => exact ⟨_,t.least _,t.least _,fun _ h => by cases h⟩
    | cons x l ih =>
      obtain ⟨m,ma,mb,u⟩ := ih
      by_cases h : t.le x a ∧ t.le x b
      · have g := (t.spec x m _).mp (t.refl _)
        refine ⟨_,(t.spec x m a).mpr ⟨h.1,ma⟩,(t.spec x m b).mpr ⟨h.2,mb⟩,?_⟩
        intro z hz za zb
        rcases List.mem_cons.mp hz with rfl|k
        · exact g.1
        · exact t.trans (u z k za zb) g.2
      · refine ⟨m,ma,mb,?_⟩
        intro z hz za zb
        rcases List.mem_cons.mp hz with rfl|k
        · exact (h ⟨za,zb⟩).elim
        · exact u z k za zb
  obtain ⟨m,ma,mb,u⟩ := aux t.all
  exact ⟨m,fun z => ⟨fun h => ⟨t.trans h ma,t.trans h mb⟩,fun h => u z (t.full z) h.1 h.2⟩⟩

theorem Below.congr {x y a b} (h : H x a) (k : H y b) : Below x y ↔ Below a b :=
  ⟨fun d => .trans (.eq h.symm) (.trans d (.eq k)),fun d => .trans (.eq h) (.trans d (.eq k.symm))⟩

/-- Antisymmetry on actual outputs modulo H. No global antisymmetry assumption. -/
theorem Realizes.antisymm {f v} (r : Realizes t f v) {x y} (hx : Closed x) (hy : Closed y)
    (d : Below (ap f x) (ap f y)) (e : Below (ap f y) (ap f x)) : H (ap f x) (ap f y) := by
  obtain ⟨_,_,all,_,same,ord⟩ := r
  obtain ⟨a,ha⟩ := all x hx
  obtain ⟨b,hb⟩ := all y hy
  have h := (ord a b).mp ((Below.congr ha hb).mp d)
  have k := (ord b a).mp ((Below.congr hb ha).mp e)
  exact ha.trans (((same a b).mpr (t.anti h k)).trans hb.symm)

/-- The join equals the least represented superset of the union.
    It need not be the union itself. -/
theorem familyJoin {F : (α → Prop) → Prop} (l : List α) (full : ∀ i, i ∈ l)
    (h : IntersectionFamily F) (A B : α → Prop) :
    ∃ J, F J ∧ ∀ U, F U →
      ((∀ i, J i → U i) ↔ (∀ i, A i → U i) ∧ (∀ i, B i → U i)) := by
  obtain ⟨K,f⟩ := enumerateFamily F l full
  refine ⟨intersection K (fun i => A i ∨ B i),
    closedIntersection h K _ (fun D hd => (f D).mp hd),fun U hu => ⟨?_,?_⟩⟩
  · intro u
    exact ⟨fun i a => u i (fun _ _ s => s i (.inl a)),
      fun i b => u i (fun _ _ s => s i (.inr b))⟩
  · rintro ⟨a,b⟩ i j
    exact j U ((f U).mpr hu) (fun k y => y.elim (a k) (b k))

end RangeH.Frontier

/-! ## Observation -/
/- Pairwise implications have an intrinsic interpretation via head solvability. -/
namespace RangeH.Frontier
open Tm (ap)
open Code

def Observes (a b : Tm) := ∀ x, Closed x → Sol (ap x a) → Sol (ap x b)

theorem spineC {u t : Tm → Tm} (h : C u t) {args : List Tm}
    (hargs : ∀ a ∈ args, Closed a) : C u (fun i => spine (t i) args) := by
  induction args generalizing t with
  | nil => exact h
  | cons a args ih =>
    exact ih (h.app (.lit (hargs _ List.mem_cons_self)))
      (fun b m => hargs b (List.mem_cons_of_mem _ m))

theorem convH {a b} (h : Conv a b) : H a b := by
  induction h with
  | beta r => exact (red_iff_beta.mpr r).eqH
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

theorem spineSol {t args} (h : Sol (spine t args)) : Sol t := by
  induction args generalizing t with
  | nil => exact h
  | cons _ _ ih => exact (ih h).left

theorem testOrder {p : Trail} (c : p.Complete) {a b} (ha : Closed a) (hb : Closed b) :
    Observes a b ↔ ∀ x, Closed x → Yes p (ap x a) → Yes p (ap x b) := by
  constructor
  · intro d x hx ax
    apply (survives c (x := ap x b) ⟨hx,hb⟩).mpr
    intro n
    obtain ⟨t,ht,e⟩ := prefixProgram p n
    obtain ⟨z,hz,g⟩ := (C.lit ht).app ((C.lit hx).app (C.arg id))
    have k (v : Tm) : H (ap z v) (p.carry (ap x v) n) := (g v).eqH.trans (e _)
    exact (k b).sol (d z hz ((k a).symm.sol
      ((survives c (x := ap x a) ⟨hx,ha⟩).mp ax n)))
  · intro d x hx ax
    obtain ⟨args,cl,q⟩ := closedSolves (t := ap x a) ⟨hx,ha⟩ ax
    obtain ⟨z,hz,g⟩ := spineC ((C.lit hx).app (C.arg id)) cl
    have e : H (ap z a) ident := (g a).eqH.trans (convH q)
    have y := d z hz (H.app (.refl _) e)
    have u : Sol (ap z b) := (survives c (x := ap z b) ⟨hz,hb⟩).mp y 0
    exact spineSol (t := ap x b) (args := args) (u.fwd (g b))

theorem coordinateImplication {α : Type} {p : Trail} (c : p.Complete)
    {r : α → Tm} (hr : ∀ i, Closed (r i)) (i j : α) :
    Observes (r i) (r j) ↔ ∀ A, Pattern p r A → A i → A j := by
  rw [testOrder c (hr _) (hr _)]
  constructor
  · rintro h A ⟨x,hx,d⟩ a
    exact (d j).mp (h _ hx ((d i).mpr a))
  · intro h x hx a
    exact h (fun k => Yes p (ap x (r k))) ⟨x,hx,fun _ => Iff.rfl⟩ a

end RangeH.Frontier

/-! ## BeyondPairs -/
namespace RangeH.Frontier

variable {α : Type}

def Sparse (A : α → Prop) := (∀ i j, A i → A j → i = j) ∨ ∀ i, A i

theorem sparseClosed (α : Type) : IntersectionFamily (@Sparse α) := by
  refine ⟨.inl (fun _ _ h => h.elim),.inr (fun _ => trivial),?_⟩
  intro A B a b
  rcases a with h|h
  · exact .inl (fun i j x y => h i j x.1 y.1)
  rcases b with k|k
  · exact .inl (fun i j x y => k i j x.2 y.2)
  exact .inr (fun i => ⟨h i,k i⟩)

theorem singletonOrder {r : α → Tm} (hr : ∀ i, Closed (r i))
    {p : Trail} (c : p.Complete) (one : ∀ i, Pattern p r (fun j => j = i)) (i j) :
    Observes (r i) (r j) ↔ i = j := by
  rw [coordinateImplication c hr i j]
  exact ⟨fun h => (h _ (one i) rfl).symm,fun h A _ a => h ▸ a⟩

/-- Two finite lists can agree in every pairwise implication within each list
    while differing on simultaneous tests. For three rows the counts are 5 and 8. -/
theorem beyondPairs {p : Trail} (c : p.Complete) (l : List α) (full : ∀ i, i ∈ l) :
    ∃ r s : α → Tm, (∀ i, Closed (r i)) ∧ (∀ i, Closed (s i)) ∧
      (∀ i j, Observes (r i) (r j) ↔ i = j) ∧
      (∀ i j, Observes (s i) (s j) ↔ i = j) ∧
      (∀ A, Pattern p r A ↔ Sparse A) ∧ ∀ A, Pattern p s A := by
  obtain ⟨r,hr,h⟩ := (classify c l full Sparse).mpr (sparseClosed α)
  obtain ⟨s,hs,k⟩ := (classify c l full (fun _ => True)).mpr
    ⟨trivial,trivial,fun _ _ _ _ => trivial⟩
  have e (i : α) : Pattern p r (fun j => j = i) :=
    (h _).mpr (.inl fun _ _ a b => a.trans b.symm)
  exact ⟨r,s,hr,hs,singletonOrder hr c e,singletonOrder hs c (fun _ => (k _).mpr trivial),
    h,fun _ => (k _).mpr trivial⟩

theorem triples :
    ∃ p : Trail, p.Complete ∧ ∃ r s : Fin 3 → Tm,
      (∀ i, Closed (r i)) ∧ (∀ i, Closed (s i)) ∧
      (∀ i j, Observes (r i) (r j) ↔ i = j) ∧
      (∀ i j, Observes (s i) (s j) ↔ i = j) ∧
      ¬ Pattern p r (fun i => i ≠ 2) ∧ Pattern p s (fun i => i ≠ 2) := by
  obtain ⟨p,c,_⟩ := concreteTrail
  obtain ⟨r,s,hr,hs,x,y,h,k⟩ := beyondPairs (α := Fin 3) c [0,1,2] (by
    intro i
    have t : i = (0 : Fin 3) ∨ i = 1 ∨ i = 2 := by omega
    simpa using t)
  refine ⟨p,c,r,s,hr,hs,x,y,?_,k _⟩
  intro u
  rcases (h _).mp u with a|b
  · exact (show (0 : Fin 3) ≠ 1 by decide) (a 0 1 (by decide) (by decide))
  · exact b 2 rfl

end RangeH.Frontier

/-! ## Lattices using exactly the sampled tuple, with no constant coordinate -/
namespace RangeH.Frontier
open Tm (ap)
open Guard Code
variable {α : Type}

theorem tupleHOn {l : List α} {u v : α → Tm} (h : ∀ i ∈ l, H (u i) (v i)) :
    H (tuple l u) (tuple l v) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    exact boxCongr (h _ List.mem_cons_self)
      (ih fun i k => h i (List.mem_cons_of_mem _ k))

namespace Table
variable (t : Table α)

open Classical in
noncomputable def positions := t.all.filter (fun r => decide (r ≠ t.zero))

theorem memPositions (i : α) : i ∈ t.positions ↔ i ≠ t.zero := by
  classical
  simp [positions,t.full i]

noncomputable def ideal (p : Trail) (a : α) :=
  vector p t.positions (fun i => t.le i a)

theorem idealOrder (p : Trail) (a b : α) : Below (t.ideal p a) (t.ideal p b) ↔ t.le a b := by
  constructor
  · intro h
    by_cases z : a = t.zero
    · rw [z]; exact t.least _
    have k := tupleReflect (l := t.positions) (u := fun i => ap p.xi (bit (t.le i a)))
      (v := fun i => ap p.xi (bit (t.le i b))) h ((t.memPositions a).mpr z)
    exact (bitCompare p _ _).mp k (t.refl a)
  · intro h
    exact tupleBelow (fun i => (bitCompare p _ _).mpr (fun e => t.trans e h)) _

/-- The actual result term beta-reduces to the tuple of Ξ(X Rᵢ) for
    precisely the nonbottom positions. A singleton uses the empty tuple. -/
theorem literal (p : Trail) (c : p.Complete) :
    ∃ f, Realizes t f (t.ideal p) ∧
      ∀ x, Red (ap f x) (sample p t.positions t.row x) := by
  obtain ⟨f,hf,k⟩ := assemble (s := id) (v := fun x i => ap p.xi (ap x (t.row i)))
    (fun i => (C.lit p.closedXi).app ((C.arg id).app (C.lit (t.rowClosed i)))) t.positions
  refine ⟨f,⟨hf,?_,?_,?_,?_,t.idealOrder p⟩,k⟩
  · intro a
    exact tupleClosed (v := fun i => ap p.xi (bit (t.le i a)))
      (fun i => ⟨p.closedXi,bitClosed _⟩) _
  · intro x hx
    obtain ⟨a,h⟩ := t.principal p c hx
    refine ⟨a,(k x).eqH.trans (tupleHOn (l := t.positions)
      (u := fun i => ap p.xi (ap x (t.row i)))
      (v := fun i => ap p.xi (bit (t.le i a))) ?_)⟩
    intro i hi
    have e := h i
    unfold Wins query at e
    rw [if_neg ((t.memPositions i).mp hi)] at e
    exact encode (x := ap x (t.row i)) c ⟨hx,t.rowClosed i⟩ _ e
  · intro a
    obtain ⟨x,hx,z⟩ := selector (t.full a)
    exact ⟨x,hx,(k x).eqH.trans (tupleH
      (u := fun i => ap p.xi (ap x (t.row i)))
      (v := fun i => ap p.xi (bit (t.le i a)))
      (fun i => .app (.refl _) (z (fun j => bit (t.le i j))).eqH) _)⟩
  · intro a b
    constructor
    · intro h
      exact t.anti ((t.idealOrder p a b).mp (.eq h)) ((t.idealOrder p b a).mp (.eq h.symm))
    · intro h; subst b; exact .refl _

end Table

/-- One fixed two-valued classifier realizes every finite nonempty
    lattice using only applications to fixed closed rows. -/
theorem sampledLattices :
    ∃ p : Trail, p.Complete ∧ Doubleton p.xi ∧ Worked p.xi ∧
      ∀ (α : Type) (t : Table α), (∀ i, Closed (t.row i)) ∧
        (∀ i, i ∈ t.positions ↔ i ≠ t.zero) ∧
        ∃ f, Realizes t f (t.ideal p) ∧
          ∀ x, Red (ap f x) (sample p t.positions t.row x) := by
  obtain ⟨p,c,w⟩ := concreteTrail
  exact ⟨p,c,p.doubleton c,w,fun _ t => ⟨t.rowClosed,t.memPositions,t.literal p c⟩⟩

end RangeH.Frontier

/-! ## Report -/
open RangeH RangeH.Frontier

example (α : Type) (t : Table α) : ∃ (f : Tm) (v : α → Tm),
    Closed f ∧ (∀ a, Closed (v a)) ∧
    (∀ x, Closed x → ∃ a, H (Tm.ap f x) (v a)) ∧
    (∀ a, ∃ x, Closed x ∧ H (Tm.ap f x) (v a)) ∧
    (∀ a b, H (v a) (v b) ↔ a = b) ∧
    (∀ a b, Below (v a) (v b) ↔ t.le a b) := everyFiniteLattice t

example : ∃ p : Trail, p.Complete ∧ Doubleton p.xi ∧ Worked p.xi ∧
    ∀ (α : Type) (l : List α), (∀ i, i ∈ l) →
      ∀ F : (α → Prop) → Prop,
        (∃ r : α → Tm, (∀ i, Closed (r i)) ∧ ∀ A,
          (∃ x, Closed x ∧ ∀ i, H (Tm.ap p.xi (Tm.ap x (r i))) (Tm.ap p.xi ident) ↔ A i) ↔ F A)
        ↔ F (fun _ => False) ∧ F (fun _ => True) ∧
            ∀ A B, F A → F B → F (fun i => A i ∧ B i) := finitePatterns

#print axioms RangeH.Frontier.survives
#print axioms RangeH.Frontier.jointYes
#print axioms RangeH.Frontier.Below.directed
#print axioms RangeH.Frontier.Directed.below
#print axioms RangeH.Frontier.strict
#print axioms RangeH.Frontier.everyFiniteLattice
#print axioms RangeH.Frontier.M3.exactDiamond
#print axioms RangeH.Frontier.M3.nondistributive
#print axioms RangeH.Frontier.M3.isMeet
#print axioms RangeH.Frontier.leastOutput
#print axioms RangeH.Frontier.finiteSample
#print axioms RangeH.Frontier.necessary
#print axioms RangeH.Frontier.exactIntersection
#print axioms RangeH.Frontier.classify
#print axioms RangeH.Frontier.vectorOrder
#print axioms RangeH.Frontier.vectorH
#print axioms RangeH.Frontier.exactSample
#print axioms RangeH.Frontier.finitePatterns
#print axioms RangeH.Frontier.Below.congr
#print axioms RangeH.Frontier.Realizes.antisymm
#print axioms RangeH.Frontier.Table.hasMeet
#print axioms RangeH.Frontier.familyJoin
#print axioms RangeH.Frontier.testOrder
#print axioms RangeH.Frontier.coordinateImplication
#print axioms RangeH.Frontier.beyondPairs
#print axioms RangeH.Frontier.triples
#print axioms RangeH.Frontier.sampledLattices
