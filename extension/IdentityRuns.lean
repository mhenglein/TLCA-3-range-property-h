import extension.ComparableRuns

/- Ignore every operator which is the identity modulo H. Test it
   on a fresh variable to recover the exact labelled argument,
   apart from a possible change to the label at its root. -/
namespace RangeH.Marks.Clock
open L Frontier Events

variable {p q r : Rank} {x y f a : L} {rs ps : List Rank} {k i m : Nat}

theorem Pop.substitute (h : Pop x r y) (s : MapL) :
    Pop (fill s x) r (fill s y) := by
  induction h with
  | beta => rw [fillFire]; exact .beta _ _ _ _ _
  | more _ _ i j => exact .more i j

namespace Events

theorem substitute (h : Run x rs) (s : MapL) (v : Run (fill s x) ps) :
    rs.length ≤ ps.length ∧ state (fill s x) rs.length = fill s (state x rs.length) := by
  induction h generalizing ps with
  | stop => exact ⟨Nat.zero_le _,rfl⟩
  | next p _ ih =>
    have z := p.substitute s
    cases v with
    | stop t => exact (t.noPop z).elim
    | next q v =>
      obtain ⟨rfl,rfl⟩ := z.unique q
      obtain ⟨l,e⟩ := ih v
      rw [List.length_cons,List.length_cons,after p,after z]
      exact ⟨Nat.succ_le_succ l,e⟩

theorem endsAtVariable (h : Run x rs) (e : Red x.raw (.v i)) :
    ∃ p, state x rs.length = v p i := by
  obtain ⟨n,t,g,k⟩ := Flow.label e x rfl
  cases t with
  | ap | lam => cases k
  | v p j =>
    cases k
    have w := finish h g (.stop (.var _ _))
    have a := stopped h
    generalize z : state x rs.length = t at w a
    cases a with
    | abs =>
      obtain ⟨_,r,_⟩ := w.1.abs
      cases r
    | app =>
      obtain ⟨_,_,r,_⟩ := w.2 rfl
      cases r
    | var =>
      have e := w.1.atVar
      change v _ _ = _ at e
      cases e
      exact ⟨_,rfl⟩

theorem bypass (e : Red f.raw ident) (h : Run (ap p f a) ps) :
    ∃ i q, 0 < i ∧ i ≤ ps.length ∧ state (ap p f a) i = rise q a := by
  let t := ap p (liftL Nat.succ f) (fresh 0)
  have r : Red t.raw (.v 0) := by
    change Red (.ap (liftL _ f).raw (.v 0)) _
    rw [rawLift]
    exact (e.mapRen Nat.succ).apL.trans (.beta _ _)
  obtain ⟨rs,h'⟩ := runExists (Sol.back (.var 0 []) r)
  obtain ⟨q,d⟩ := endsAtVariable h' r
  have pos : 0 < rs.length := by
    cases rs with
    | nil => cases d
    | cons => exact Nat.zero_lt_succ _
  let s := consL a fresh
  have eq : fill s t = ap p f a := by
    change ap _ (fill s (liftL Nat.succ f)) (rise zero a) = _
    rw [fillLift,riseZero]
    exact congrArg (fun x => ap p x a) (fillId f)
  rw [← eq] at h ⊢
  obtain ⟨l,j⟩ := substitute h' s h
  rw [d] at j
  exact ⟨_,_,pos,l,j⟩

/-- The extra freedom to raise a root after a move preserves
    accessibility. This lets a whole identity call count as descent
    to the argument even if its actual prefix has large ranks. -/
def Hop (m : Nat) (y x : L) := ∃ z p, Move m z x ∧ y = rise p z

theorem hop (w : Move m y x) : Hop m y x := ⟨_,zero,w,(riseZero _).symm⟩

theorem hops (w : Relation.TransGen (Move m) y x) : Relation.TransGen (Hop m) y x := by
  induction w with
  | single w => exact .single (hop w)
  | tail _ w i => exact .tail i (hop w)

theorem accessible (m : Nat) (x : L) : Acc (Hop m) x := by
  suffices h : ∀ p, Acc (Hop m) (rise p x) by simpa only [riseZero] using h zero
  have s := safeAll m x
  induction s with
  | intro x _ ih =>
    intro p
    constructor
    rintro _ ⟨z,q,w,rfl⟩
    have step {r} (h : Head (rise p x) r z) (lt : height r < m) :
        Acc (Hop m) (rise q z) := by
      obtain ⟨_,e,rfl⟩ := h.riseInv
      rw [riseRise]
      exact ih _ (.head e lt) _
    cases x with
    | v => cases w with | head d t => exact step d t
    | ap =>
      cases w with
      | left => exact ih _ (.left ..) _
      | right => exact ih _ (.right ..) _
      | head d t => exact step d t
    | lam =>
      cases w with
      | under => exact ih _ (.under ..) _
      | head d t => exact step d t

theorem add (x : L) (i j : Nat) : state x (i+j) = state (state x i) j := by
  induction i generalizing x with
  | zero => rw [Nat.zero_add,state]
  | succ i ih => rw [Nat.succ_add,state,state,ih]

theorem tail (h : Run x rs) (d : i ≤ rs.length) :
    ∃ ps, Run (state x i) ps ∧ i + ps.length = rs.length := by
  induction i generalizing x rs with
  | zero => exact ⟨_,h,Nat.zero_add _⟩
  | succ i ih =>
    cases h with
    | stop => cases d
    | next p h =>
      obtain ⟨_,q,z⟩ := ih h (Nat.le_of_succ_le_succ d)
      rw [after p,List.length_cons]
      exact ⟨_,q,by omega⟩

def Reach (m : Nat) (x : L) (i : Nat) :=
  x = state x i ∨ Relation.TransGen (Hop m) (state x i) x

theorem extend (h : Reach m x i) (w : Relation.TransGen (Hop m) (state x k) (state x i)) :
    Reach m x k := by
  rcases h with eq|g
  · rw [← eq] at w
    exact .inr w
  exact .inr (w.trans g)

end Events

variable {t u : Tm}

def IdentityCall (x : Tm) := ∃ f a, x = Tm.ap f a ∧ H f ident

theorem comparableIdentity (h : Below t u) (s : Sol t) : Red t ident ↔ Red u ident := by
  have unique {a} (p : Red ident a) : a = ident := by
    obtain ⟨_,rfl,d⟩ := Guard.splitLam p
    have fixed {b} (e : Red (.v 0) b) : b = .v 0 := by
      generalize w : Tm.v 0 = a at e
      induction e with
      | refl => rfl
      | step k _ ih => cases w; cases k; exact ih rfl
    rw [fixed d]
    rfl
  obtain ⟨_,_,i,j,w⟩ := h.directed
  constructor
  · intro e
    obtain ⟨_,g,r⟩ := i.join e
    obtain ⟨_,q,l⟩ := followLeft w g
    rw [unique r] at l
    cases l with
    | erase d => exact (d sol_ident).elim
    | abs k =>
      cases k with
      | erase d => exact (d (.var _ _)).elim
      | var => exact j.trans q
  intro e
  obtain ⟨_,g,r⟩ := j.join e
  obtain ⟨_,q,l⟩ := followRight w g
  rw [unique r] at l
  have b := s.fwd (i.trans q)
  cases l with
  | erase d => exact (d b).elim
  | abs k =>
    cases k with
    | erase d => cases b with | under b => exact (d b).elim
    | var => exact i.trans q

theorem identityIff : H t ident ↔ Red t ident :=
  ⟨fun h => (comparableIdentity (.eq h.symm) sol_ident).mp (.refl _),Red.eqH⟩

theorem Parts.identity (h : Parts t u) (s : Sol t) : IdentityCall t ↔ IdentityCall u := by
  obtain ⟨_,_,_,_,rfl,rfl,d,_⟩ := h
  rw [IdentityCall,IdentityCall]
  constructor
  · rintro ⟨_,_,e,k⟩
    cases e
    exact ⟨_,_,rfl,((comparableIdentity d s.left).mp (identityIff.mp k)).eqH⟩
  rintro ⟨_,_,e,k⟩
  cases e
  exact ⟨_,_,rfl,((comparableIdentity d s.left).mpr (identityIff.mp k)).eqH⟩

namespace Events

theorem jump (h : Run x rs) (l : i < rs.length) (e : Reach m x i)
    (a : IdentityCall (state x i).raw) :
    ∃ j, i < j ∧ j ≤ rs.length ∧ Reach m x j := by
  obtain ⟨ps,v,g⟩ := tail h (Nat.le_of_lt l)
  obtain ⟨_,w⟩ := get h l
  obtain ⟨p,f,b,eq⟩ := w.source
  rw [eq] at v a
  obtain ⟨_,_,u,y⟩ := a
  cases u
  obtain ⟨k,q,lt,le,z⟩ := bypass (identityIff.mp y) v
  refine ⟨i+k,by omega,by omega,extend e ?_⟩
  rw [add,eq,z]
  exact .single ⟨b,q,.right ..,rfl⟩

theorem select (h : Run x rs) (m : Nat) :
    Choice m rs.length x (fun i => i ≤ rs.length ∧ Reach m x i)
      (fun i => ¬ IdentityCall (state x i).raw) := by
  have aux (j i : Nat) (d : i ≤ rs.length) (size : rs.length ≤ j + i) (e : Reach m x i) :
      Choice m rs.length x (fun i => i ≤ rs.length ∧ Reach m x i)
        (fun i => ¬ IdentityCall (state x i).raw) := by
    induction j generalizing i with
    | zero =>
      have : i = rs.length := by omega
      subst i
      exact .inl ⟨d,e⟩
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le d with l|rfl
      · by_cases b : height (score x i) < m
        · obtain ⟨_,p⟩ := get h l
          apply ih (i+1) l (by omega) (extend e ?_)
          rw [add,after p,state]
          exact hops (p.path b)
        by_cases a : IdentityCall (state x i).raw
        · obtain ⟨k,t,u,r⟩ := jump h l e a
          exact ih k u (by omega) r
        exact .inr ⟨i,l,Nat.le_of_not_gt b,⟨d,e⟩,a⟩
      exact .inl ⟨d,e⟩
  exact aux rs.length 0 (Nat.zero_le _) (by omega) (.inl rfl)

end Events

theorem OrderedRun.withoutIdentity {p s} (h : OrderedRun k t p s) (a : Sol t)
    (e : ∃ i, i ≤ k ∧ ¬ IdentityCall (s i)) :
    ∀ i, i ≤ k → ¬ IdentityCall (s i) := by
  obtain ⟨j,b,r⟩ := e
  have live (i) (l : i ≤ k) := a.fwd (h.source _ l).1.red
  intro i l g
  apply r
  rcases Nat.lt_trichotomy i j with lt|rfl|lt
  · exact ((h.ordered i j lt b).identity (live i l)).mp g
  · exact g
  exact ((h.ordered j i lt l).identity (live j b)).mpr g

/-- Select only pre-event applications whose operators differ from
    the identity in H. -/
def ProperRun (k : Nat) (t : Tm) (p : Nat → Nat) (s : Nat → Tm) :=
  OrderedRun k t p s ∧ ∀ i, i ≤ k → ¬ IdentityCall (s i)

def ChainBound (x : Tm) := ∃ k, ∀ a, Inside x a → Sol a → ∀ p s, ¬ ProperRun (k+1) a p s

theorem Sequence.proper {p s v} (h : Sequence k t u p s v) (a : Sol t)
    (e : ∃ i, i ≤ k ∧ ¬ IdentityCall (s i)) : ProperRun k t p s ∧ ProperRun k u p v := by
  obtain ⟨l,r⟩ := h.both a
  have d := l.withoutIdentity a e
  refine ⟨⟨l,d⟩,r,?_⟩
  intro i b g
  exact d i b (((h.same a b).identity (a.fwd (l.source i b).1.red)).mpr g)

end RangeH.Marks.Clock
