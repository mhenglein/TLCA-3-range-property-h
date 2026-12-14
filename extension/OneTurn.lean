import extension.ClockDescent

/- A syntactic class on which the new obstruction is absolute.
   Each abstraction returns another abstraction, or has a variable
   head free in the whole term. Head size and total size may grow. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard

inductive FreeHead (n : Nat) : Tm → Prop where
  | var {i} : n ≤ i → FreeHead n (v i)
  | app {f a} : FreeHead n f → FreeHead n (ap f a)

inductive StableHead (n : Nat) : Tm → Prop where
  | free {a} : FreeHead n a → StableHead n a
  | abs (a) : StableHead n (lam a)

inductive Core : Nat → Tm → Prop where
  | var {n} (i) : Core n (v i)
  | app {n f a} : Core n f → Core n a → Core n (ap f a)
  | abs {n a} : Core (n+1) a → StableHead (n+1) a → Core n (lam a)

variable {n m : Nat} {f a b x y : Tm}

theorem FreeHead.neutral (h : FreeHead n a) : Neutral a := by
  induction h with
  | var => exact .var _
  | app _ i => exact .app i

theorem StableHead.renamed {r} (h : StableHead n a)
    (k : ∀ i, n ≤ i → m ≤ r i) : StableHead m (ren r a) := by
  cases h with
  | abs => exact .abs _
  | free h =>
    apply StableHead.free
    induction h with
    | var h => exact .var (k _ h)
    | app _ i => exact .app i

theorem Core.renamed {r} (h : Core n a) (k : ∀ i, n ≤ i → m ≤ r i) :
    Core m (ren r a) := by
  induction h generalizing r m with
  | var => exact .var _
  | app _ _ i j => exact .app (i k) (j k)
  | @abs n a _ e i =>
    have z : ∀ t, n+1 ≤ t → m+1 ≤ inc r t := by
      intro t l
      cases t with
      | zero => omega
      | succ t => exact Nat.succ_le_succ (k t (Nat.le_of_succ_le_succ l))
    exact .abs (i z) (e.renamed z)

theorem StableHead.subst {s} (h : StableHead n a)
    (k : ∀ i, n ≤ i → FreeHead m (s i)) : StableHead m (sub s a) := by
  cases h with
  | abs => exact .abs _
  | free h =>
    apply StableHead.free
    induction h with
    | var h => exact k _ h
    | app _ i => exact .app i

private theorem FreeHead.upward (h : FreeHead n a) :
    FreeHead (n+1) (ren Nat.succ a) := by
  induction h with
  | var l => exact .var (Nat.succ_le_succ l)
  | app _ i => exact .app i

theorem Core.subst {s} (h : Core n a) (k : ∀ i, Core m (s i))
    (e : ∀ i, n ≤ i → FreeHead m (s i)) : Core m (sub s a) := by
  induction h generalizing s m with
  | var => exact k _
  | app _ _ i j => exact .app (i k e) (j k e)
  | @abs n a _ g i =>
    have z : ∀ t, n+1 ≤ t → FreeHead (m+1) (up s t) := by
      intro t h
      cases t with
      | zero => omega
      | succ t =>
        change FreeHead _ (ren Nat.succ (s t))
        have l := e t (Nat.le_of_succ_le_succ h)
        exact l.upward
    refine .abs (i ?_ z) (g.subst z)
    intro t
    cases t with
    | zero => exact .var _
    | succ t => exact (k t).renamed (r := Nat.succ) (fun _ l => Nat.succ_le_succ l)

theorem StableHead.par (h : StableHead n a) (p : Par a b) : StableHead n b := by
  cases h with
  | abs => cases p; exact .abs _
  | free h =>
    apply StableHead.free
    induction h generalizing b with
    | var l => cases p; exact .var l
    | app h i =>
      cases p with
      | ap d => exact .app (i d)
      | beta => cases h

theorem Core.par (h : Core n a) (p : Par a b) : Core n b := by
  induction p generalizing n with
  | var => exact h
  | ap _ _ i j => cases h with | app l r => exact .app (i l) (j r)
  | lam d i => cases h with | abs l r => exact .abs (i l) (r.par d)
  | beta _ _ i j =>
    cases h with | app l r =>
    cases l with | abs l _ =>
    refine (i l).subst ?_ ?_
    · intro t
      cases t with
      | zero => exact j r
      | succ => exact .var _
    intro t s
    cases t with
    | zero => omega
    | succ => exact .var (Nat.le_of_succ_le_succ s)

theorem Core.red (h : Core n a) (p : Red a b) : Core n b := by
  induction p with
  | refl => exact h
  | step d _ i => exact i (h.par d)

theorem Turn.red (h : Turn a b) : Red a b := by
  induction h with
  | beta => exact .beta _ _
  | more _ _ i j => exact i.apL.trans j

theorem StableHead.noTurn (h : StableHead n a) (e : Turn a b) : False := by
  cases h with
  | abs => cases e
  | free h =>
    have p := h.neutral
    clear h
    induction e with
    | beta => cases p with | app p => cases p
    | more _ _ i => cases p with | app p => exact i p

theorem Core.stop (h : Core n a) (e : Turn a b) : StableHead n b := by
  induction e with
  | beta =>
    cases h with | app h _ =>
    cases h with | abs _ s =>
    apply s.subst
    intro i k
    cases i with
    | zero => omega
    | succ => exact .var (Nat.le_of_succ_le_succ k)
  | more k _ _ i => exact i (h.red k.red.apL)

theorem Core.inside (h : Core n a) (e : Inside a b) : Core n b := by
  induction e with
  | refl => exact h
  | left _ ih => cases ih with | app k => exact k
  | right _ ih => cases ih with | app _ k => exact k
  | under _ ih =>
    cases ih with | abs k =>
    simpa only [ren_id] using k.renamed (m := n) (r := id) (by intro i l; simp; omega)
  | next _ k ih => exact ih.red k.red

theorem Core.one (h : Core n a) (e : Inside a b) (r : Turns m b x) : m ≤ 1 := by
  have k := h.inside e
  cases r with
  | nil => omega
  | next l r =>
    cases r with
    | nil => exact Nat.le_refl _
    | next u => exact ((k.stop l).noTurn u).elim

/-- Only the first term has a syntactic restriction. The second
    comparison can use any reducts at all. -/
theorem Core.separates (h : Core n a) (p : Below a b) (q : Below b a) : H a b := by
  obtain ⟨_,_,l,r,i⟩ := p.directed
  have e := boundedTurns i ((Below.congr r.eqH l.eqH).mp q)
    ⟨1,fun _ _ _ w _ => (h.red l).one w⟩
  exact l.eqH.trans (e.eqH.trans r.eqH.symm)

/-- This conclusion also survives closing a free variable. -/
theorem closeOne (h : ∀ b, Below a b → Below b a → H a b)
    (p : Below (lam a) b) (q : Below b (lam a)) : H (lam a) b := by
  by_cases s : Sol (lam a)
  · obtain ⟨_,_,l,r,i⟩ := p.directed
    obtain ⟨_,rfl,_⟩ := splitLam l
    cases i with
    | erase e => exact (e (s.fwd l)).elim
    | abs =>
      have x := (Below.congr (.refl _) r.eqH).mp p
      have y := (Below.congr r.eqH (.refl _)).mp q
      exact (H.abs (h _ (bodyBelow x) (bodyBelow y))).trans r.eqH.symm
  obtain ⟨_,_,l,r,i⟩ := q.directed
  exact (H.toBot s).trans (H.toBot (fun e => s ((i.sol (e.fwd l)).back r))).symm

namespace Growing

/- In named syntax D = λs z. h (s s (h z)). -/
def seed : Tm := lam (lam (ap (v 2) (ap (ap (v 1) (v 1)) (ap (v 2) (v 0)))))
def run (a : Tm) := ap (ap seed seed) a
def layer (a : Tm) := ap (v 0) a
def body := ap (v 1) (ap (ap (wk seed) (wk seed)) (ap (v 1) (v 0)))
def slot (a : Tm) := ap (lam body) a
def exampleTerm := lam (slot (v 0))

def nest : Nat → Tm → Tm
  | 0, a => a
  | i+1, a => layer (nest i a)

theorem closed : Closed exampleTerm := by
  simp [exampleTerm,slot,body,seed,wk,ren,inc,Bdd]

private theorem generate (x) : Red (run x) (slot x) := (Red.beta _ _).ap (.refl _)
private theorem openSlot (x) : Red (slot x) (layer (run (layer x))) := Red.beta _ _
private theorem innerCore : Core 0 (slot (v 0)) := by
  have h : Core 0 seed :=
    .abs (.abs (.app (.var _) (.app (.app (.var _) (.var _)) (.app (.var _) (.var _))))
      (.free (.app (.var (by decide))))) (.abs _)
  exact ((h.app h).app (.var 0)).red (generate _)

theorem separates (p : Below exampleTerm b) (q : Below b exampleTerm) : H exampleTerm b :=
  closeOne (fun _ => innerCore.separates) p q

private theorem nestPass (n x) : pass (nest n x) = nest n (pass x) := by
  induction n with
  | zero => rfl
  | succ n i => exact congrArg layer i

theorem develops (i) : passes i exampleTerm =
    lam (nest i (slot (nest i (v 0)))) := by
  induction i with
  | zero => rfl
  | succ i h =>
    rw [show i+1 = 1+i by omega,passesSum,h]
    change lam (pass (nest i (slot (nest i (v 0))))) = _
    rw [nestPass]
    have s (x) : pass (slot x) = layer (slot (layer (pass x))) := rfl
    have g (i x) : nest i (layer x) = layer (nest i x) := by
      induction i with
      | zero => rfl
      | succ _ ih => exact congrArg layer ih
    rw [s,nestPass,g,Nat.add_comm 1 i]
    rfl

private theorem varFixed (h : Red (v 0) a) : a = v 0 := by
  generalize e : v 0 = b at h
  induction h with
  | refl => rfl
  | step i _ k => cases e; cases i; exact k rfl

private theorem split (h : Red (layer a) b) : ∃ u, b = layer u ∧ Red a u := by
  obtain ⟨_,_,rfl,g,f⟩ := splitNeutral (.var 0) h
  rw [varFixed g]
  exact ⟨_,rfl,f⟩

private theorem nestFixed (i) (h : Red (nest i (v 0)) a) : a = nest i (v 0) := by
  induction i generalizing a with
  | zero => exact varFixed h
  | succ i ih =>
    obtain ⟨_,rfl,g⟩ := split h
    exact congrArg layer (ih g)

private theorem nestSize (i) : liveSize (nest i (v 0)) = 2*i+1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [nest,layer,liveSize,if_pos (.app (.var 0 _)),liveSize,ih]
    omega

private theorem layerSize (a) : pendingSize a ≤ pendingSize (layer a) := by
  rw [layer,pendingSize,if_pos (.var 0)]
  exact Nat.le_max_right _ _

private theorem nonNeutral (h : Red (ap seed seed) f) : ¬ Neutral f := by
  intro e
  have g : Red (ap seed seed) (lam body) := .beta _ _
  obtain ⟨_,i,j⟩ := h.join g
  obtain ⟨_,rfl,_⟩ := splitLam j
  have aux {a b} (e : Neutral a) (p : Red a b) : Neutral b := by
    induction p with
    | refl => exact e
    | step p _ ih => exact ih (e.par p)
  cases aux e i

private theorem grows (i) (h : Red (run (nest i (v 0))) a) :
    2*i+2 ≤ pendingSize a := by
  have aux (n) (i) (a) (h : Red (run (nest i (v 0))) a) (k : depth a < n) :
      2*i+2 ≤ pendingSize a := by
    induction n generalizing a i with
    | zero => omega
    | succ n ih =>
      rcases splitApp h with ⟨f,_,rfl,r,s⟩|⟨b,p,q⟩
      · have eq := nestFixed _ s
        rw [eq] at h ⊢
        have live : Sol (run (nest i (v 0))) :=
          Sol.back (.app (.var 0 _)) ((generate _).trans (openSlot _))
        rw [pendingSize,if_neg (nonNeutral r),liveSize,if_pos (live.fwd h),nestSize]
        omega
      have l : Red (lam body) (lam b) :=
        forceLam (f := seed) (b := lam (ap (v 2) (ap (ap (v 1) (v 1)) (ap (v 2) (v 0))))) (fun _ e => e) p
      have u : Red (layer (run (nest (i+1) (v 0)))) a :=
        (contract (x := nest i (v 0)) l).trans q
      obtain ⟨t,rfl,v⟩ := split u
      have j := ih (i+1) t v (by simp only [layer,depth] at k; omega)
      have := layerSize t
      omega
  exact aux _ _ _ h (Nat.lt_succ_self _)

/-- Arbitrary later contractions cannot reverse the linear growth. -/
theorem permanent (i) (h : Red (passes i exampleTerm) a) : 2*i+2 ≤ pendingSize a := by
  rw [develops] at h
  obtain ⟨_,rfl,p⟩ := splitLam h
  rw [pendingSize]
  have aux (n) {x y} (p : Red (nest n x) y) (h : ∀ u, Red x u → 2*i+2 ≤ pendingSize u) :
      2*i+2 ≤ pendingSize y := by
    induction n generalizing y with
    | zero => exact h _ p
    | succ n ih =>
      obtain ⟨_,rfl,d⟩ := split p
      exact Nat.le_trans (ih d) (layerSize _)
  exact aux _ p (fun _ r => grows i ((generate _).trans r))

end Growing

end RangeH.Marks.Clock
