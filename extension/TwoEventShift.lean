import extension.TwoEventErase
import extension.TwoEventSwitch

/- The shift test on the original finite data. Price the leaf
   of the supplied identity alone. The upper reduction starts at
   F I and the lower one at F (λx.Ω). -/
namespace RangeH.Marks.Clock.TwoEvent.History.Signed
open Frontier Tm

variable {x y a b : L} {n : Nat} {v : Nat → Rate} {k : Nat}
  {f l r t : Tm} {P Q : List Word}

theorem Lift.interval (h : Lift b a v n) (e : Return x y a b) (A : List Nat)
    (w : A.length ≤ n) (u : ∀ i, i ≤ n → Inside A (v i))
    (m : v 0 = unitRate k) (d : 4 ≤ k) (j : Approx (strip k y) t) (s : Approx t y.raw) :
    Sync (strip k y) t ∧ Sync t y.raw := by
  have z := h.finite e A w u
  rw [m] at z
  have i := z.erase d
  have f := i.interval j s
  exact ⟨f,f.symm.trans i⟩

theorem ends (e : Return x y a b) (v : Nat → Rate) (n : Nat)
    (q : ∀ i, i < n → Match (AtRate (v i) (v (i+1))) b a)
    (z : Dies (v n) y) : Dies (v 0) y := by
  induction n with
  | zero => exact z
  | succ n i => exact i (fun j k => q j (by omega)) (transfer e (q n (by omega)) z)

def low (t : L) := L.ap unit t (.lam unit (name 1 bot))
def high (t : L) := L.ap unit t (.lam unit (.v (base [4]) 0))

theorem paired (t : L) : Match Eq (low t) (high t) := by
  have e : Match Eq t t := by
    induction t with
    | v => exact .var _ rfl
    | lam _ _ i => exact .abs rfl i
    | ap _ _ _ i j => exact .app rfl i j
  exact .app rfl e (.abs rfl (.erase (by rw [name.raw]; exact not_sol_bot)))

theorem source (t : L) (c : strip 4 t = t.raw) :
    Twin (strip 4 (high t)) (low t).raw := by
  change Twin _ (ap t.raw (lam (name 1 bot).raw))
  rw [name.raw]
  simp [high,strip,unit,base,c]
  exact .refl _ _

theorem clean (f n) (m : 1 ≤ n) : strip 4 (name n f) = f := by
  have e : n ≠ 0 := by omega
  induction f generalizing n with
  | v => simp [name,strip,base,e]
  | lam _ i => simp [name,strip,base,e,i _ (by omega : 1 ≤ 2*n+1)]
  | ap _ _ i j =>
    simp [name,strip,base,e,i _ (by omega : 1 ≤ 2*n+1),j _ (by omega : 1 ≤ 2*n+2)]

theorem given (c : Closed f) (p : Red (ap f ident) l)
    (q : Red (ap f (Tm.v 0)) r) (i : Approx l r) :
    ∃ a b, a.raw = inst r (lam bot) ∧ b.raw = l ∧ Return (low (name 1 f)) (high (name 1 f)) a b := by
  have d : (high (name 1 f)).raw = ap f ident :=
    congrArg (fun t => ap t ident) (name.raw ..)
  have m : (low (name 1 f)).raw = ap f (lam bot) := by
    change ap (name 1 f).raw (lam (name 1 bot).raw) = _
    rw [name.raw,name.raw]
  have t := q.mapSub (s := push (lam bot) Tm.v) (fun _ => .refl _)
  rw [sub,c.fixed] at t
  obtain ⟨_,a,g,h⟩ := Trip.label t _ m
  obtain ⟨_,b,j,k⟩ := Trip.label p _ d
  refine ⟨_,_,h,k,paired _,⟨_,_,g,j⟩,?_⟩
  rw [h,k]
  have w := i.mapSub (s := push (lam bot) Tm.v) (r := push (lam bot) Tm.v)
    (fun _ => .refl _ _)
  have cl : Closed l := p.bdd ⟨c,ci⟩
  rwa [cl.fixed] at w

theorem Lift.input {t : L} (h : Lift b a v n) (e : Return (low t) (high t) a b)
    (c : strip 4 t = t.raw) (A : List Nat) (w : A.length ≤ n)
    (u : ∀ i, i ≤ n → Inside A (v i)) (m : v 0 = unitRate 4) :
    H (ap t.raw ident) (ap t.raw bot) := by
  have z := h.finite e A w u
  rw [m] at z
  have r := (z.erase (by decide)).eqH.symm.trans (source t c).eqH
  change H (ap t.raw ident) (ap t.raw (lam (name 1 bot).raw)) at r
  rw [name.raw] at r
  exact r.trans (.app (.refl _) absBot)

theorem obstruction (c : Closed f) (p : Red (ap f ident) l)
    (q : Red (ap f (Tm.v 0)) r) (i : Approx l r) (d : ¬ H (ap f ident) (ap f bot)) :
    ∃ a b, a.raw = inst r (lam bot) ∧ b.raw = l ∧
      Return (low (name 1 f)) (high (name 1 f)) a b ∧
      ∀ A v, v 0 = unitRate 4 → (∀ j, j ≤ A.length → Inside A (v j)) →
        ¬ Lift b a v A.length := by
  obtain ⟨a,b,w,t,e⟩ := given c p q i
  refine ⟨_,_,w,t,e,?_⟩
  intro A v k u s
  have h := s.input e (by rw [clean _ _ (by decide),name.raw]) A (Nat.le_refl _) u k
  rw [name.raw] at h
  exact d h

end RangeH.Marks.Clock.TwoEvent.History.Signed
