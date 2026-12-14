import extension.ForkRuns

/- Inspect the last application in the open body of an operator.
   If its left child cannot reduce to a lambda, the application
   survives every reduction before the actual argument is supplied. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard

def Blocked (f : Tm) := ∀ b, ¬ Red f (lam b)

/-- Count consecutive calls with a persistent last application in
    the open body. Reductions of the operator are allowed at each stage. -/
inductive Calls : Nat → Tm → Prop where
  | zero (t) : Calls 0 t
  | more {n f a g b} : Red f (lam (ap g b)) → Blocked g →
      Calls n (inst (ap g b) a) → Calls (n+1) (ap f a)

variable {t u f a g b x y z d w : Tm} {m n : Nat}

theorem Blocked.red (h : Blocked f) (p : Red f g) : Blocked g :=
  fun _ e => h _ (p.trans e)

theorem Blocked.split (h : Blocked f) (p : Red (ap f a) t) :
    ∃ g b, t = ap g b ∧ Red f g ∧ Red a b := by
  rcases splitApp p with l|⟨_,e,_⟩
  · exact l
  exact (h _ e).elim

theorem Blocked.compare (p : Approx f g) (s : Sol f) : Blocked f ↔ Blocked g := by
  constructor
  · intro h b e
    obtain ⟨_,k,r⟩ := followRight p e
    cases r with
    | erase d => exact d (s.fwd k)
    | abs => exact h _ k
  intro h b e
  obtain ⟨_,k,r⟩ := followLeft p e
  cases r with
  | erase d => exact d (s.fwd e)
  | abs => exact h _ k

theorem Calls.bound (h : Calls n t) (e : EvalN t [] m) : 2*n ≤ m := by
  induction h generalizing m with
  | zero => omega
  | more p _ _ i =>
    obtain ⟨_,_,u⟩ := e.red p.apL
    cases u with | app u =>
    cases u with | pop u =>
    have := i u
    omega

theorem Calls.last (s : Sol t) : ∃ n, Calls n t ∧ ¬ Calls (n+1) t := by
  apply Classical.byContradiction
  intro e
  have all (k) : Calls k t := by
    induction k with
    | zero => exact .zero _
    | succ _ i => exact Classical.byContradiction fun h => e ⟨_,i,h⟩
  obtain ⟨n,w⟩ := s.toN
  have := (all (n+1)).bound w
  omega

theorem Calls.parts (p : Red f g) (q : Red a b) :
    Calls n (ap f a) ↔ Calls n (ap g b) := by
  induction n generalizing f a g b with
  | zero => exact ⟨fun _ => .zero _,fun _ => .zero _⟩
  | succ n i =>
    have supply {x y a b} (r : Red x y) (s : Red a b) : Red (inst x a) (inst y b) := by
      apply r.mapSub
      intro j
      cases j with
      | zero => exact s
      | succ => exact .refl _
    constructor
    · intro h
      cases h with | more l k h =>
      obtain ⟨_,r,t⟩ := p.join l
      obtain ⟨_,rfl,d⟩ := splitLam t
      obtain ⟨_,_,rfl,v,w⟩ := k.split d
      exact .more r (k.red v) ((i (supply v q) (supply w q)).mp h)
    intro h
    cases h with | more l k h =>
    exact .more (p.trans l) k
      ((i (supply (.refl _) q) (supply (.refl _) q)).mpr h)

theorem Calls.compare (l : Approx x y) (s : Sol x) : Calls n x ↔ Calls n y := by
  induction n generalizing x y with
  | zero => exact ⟨fun _ => .zero _,fun _ => .zero _⟩
  | succ n i =>
    cases l with
    | erase d => exact (d s).elim
    | var | abs => constructor <;> intro h <;> cases h
    | @app f g a b p q =>
      constructor
      · intro h
        cases h with | more r k h =>
        obtain ⟨_,w,l⟩ := followLeft p r
        have t := s.left.fwd r
        cases l with
        | erase d => exact (d t).elim
        | abs l =>
          cases t with | under t =>
          cases l with
          | erase d => exact (d t).elim
          | app v z =>
            exact .more w ((Blocked.compare v (Sol.left t)).mp k)
              ((i ((Shape.app v z).plug q) (s.fwd (r.apL.trans (.beta _ _)))).mp h)
      intro h
      cases h with | more r k h =>
      obtain ⟨_,w,l⟩ := followRight p r
      have t := s.left.fwd w
      cases l with
      | erase d => exact (d t).elim
      | abs l =>
        cases t with | under t =>
        cases l with
        | erase d => exact (d t).elim
        | app v z =>
          exact .more w ((Blocked.compare v (Sol.left t)).mpr k)
            ((i ((Shape.app v z).plug q) (s.fwd (w.apL.trans (.beta _ _)))).mpr h)

theorem Calls.ordered (l : Parts x y) (s : Sol x) : Calls n x ↔ Calls n y := by
  obtain ⟨_,_,_,_,rfl,rfl,d,k⟩ := l
  obtain ⟨_,_,p,q,g⟩ := d.directed
  obtain ⟨_,_,a,b,v⟩ := k.directed
  exact (parts p a).trans ((compare (.app g v) (s.fwd (p.ap a))).trans (parts q b).symm)

end RangeH.Marks.Clock
