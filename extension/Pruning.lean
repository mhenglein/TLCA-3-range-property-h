import extension.Obstruction
import extension.HeadClocks

/- Pulling a structural approximation backwards through a substitution.
   Different occurrences of a duplicated argument can be pruned
   independently. We first isolate the cases that avoid this problem. -/
namespace RangeH.Marks
open Tm Frontier Code

/-- Occurrences of a specified free index, also under binders. -/
def uses (k : Nat) : Tm → Nat
  | v i => if k = i then 1 else 0
  | lam b => uses (k+1) b
  | ap f x => uses k f + uses k x

/-- All solvable prunings are equal to the argument in H. -/
def Indivisible (a : Tm) := ∀ t, Approx t a → Sol t → H t a

variable {a b u t x y : Tm} {k : Nat}

theorem variableIndivisible (i) : Indivisible (v i) := by
  intro t p s
  cases p with
  | var => exact .refl _
  | erase h _ => exact (h s).elim

theorem lambdaIndivisible (h : Indivisible a) : Indivisible (lam a) := by
  intro t p s
  cases p with
  | abs e => cases s with | under s => exact .abs (h _ e s)
  | erase n _ => exact (n s).elim

theorem holeIndivisible (h : ¬ Sol a) : Indivisible a :=
  fun _ p s => (h (p.sol s)).elim

private theorem keepNames (e : Approx a b) {r} (h : ren r b = b) : Twin a (ren r a) := by
  induction e generalizing r with
  | var i => rw [h]; exact .var _
  | erase u _ => exact .erase u (fun _ t => u (Sol.pullRen t))
  | abs _ ih =>
    rw [ren] at h ⊢
    exact .abs (ih (lam.inj h))
  | app _ _ ih ik =>
    rw [ren] at h ⊢
    exact .app (ih (ap.inj h).1) (ik (ap.inj h).2)

/-- A pruning can introduce fresh names only in unsolvable subterms. -/
theorem undoRen {r s : Nat → Nat} (h : ∀ i, s (r i) = i)
    (p : Approx t (ren r a)) : Approx (ren s t) a ∧ Twin t (ren r (ren s t)) := by
  have u : ren s (ren r a) = a := by
    rw [ren_ren,show (fun i => s (r i)) = id from funext h,ren_id]
  have e := p.mapRen s
  rw [u] at e
  refine ⟨e,?_⟩
  rw [ren_ren]
  exact keepNames p (by rw [← ren_ren,u])

private theorem replaceAt (x k) : replace x k k = ren (fun i => i+k) x := by
  induction k with
  | zero => exact (ren_id x).symm
  | succ k ih =>
    change wk (replace x k k) = _
    rw [ih,wk,ren_ren]; rfl

private theorem replaceOther {i} (h : k ≠ i) :
    ∃ j, ∀ x, replace x k i = v j := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => contradiction
    | succ i => exact ⟨i,fun _ => rfl⟩
  | succ k ih =>
    cases i with
    | zero => exact ⟨0,fun _ => rfl⟩
    | succ i =>
      obtain ⟨j,e⟩ := ih (i := i) (by omega)
      exact ⟨j+1,fun x => by change wk (replace x k i) = _; rw [e]; rfl⟩

private theorem unused (h : uses k b = 0) (x y) :
    sub (replace x k) b = sub (replace y k) b := by
  induction b generalizing k with
  | v i =>
    have d : k ≠ i := by simpa [uses] using h
    obtain ⟨j,e⟩ := replaceOther d
    exact (e x).trans (e y).symm
  | lam b ih => exact congrArg lam (ih (k := k+1) h)
  | ap f t ih ik =>
    rw [uses] at h
    rw [sub,sub,ih (k := k) (by omega),ik (k := k) (by omega)]

private theorem zeroBot (k) : uses k bot = 0 := by
  simp [bot,delta,uses]

/-- Structural enlargements that preserve the H-class. -/
structure Filling (t u : Tm) : Prop where
  approx : Approx t u
  eqH : H t u

theorem Filling.ofTwin (e : Twin t u) : Filling t u := ⟨forgetTwin e,e.eqH⟩

theorem Filling.abs (p : Filling t u) : Filling (lam t) (lam u) :=
  ⟨.abs p.approx,.abs p.eqH⟩

theorem Filling.app (p : Filling t u) (q : Filling x y) : Filling (ap t x) (ap u y) :=
  ⟨.app p.approx q.approx,.app p.eqH q.eqH⟩

/-- A pruning of b[a] lifts to prunings of b and a up to an H-equal
    enlargement. When the argument is indivisible it can be kept
    unchanged, putting each erasure in the body instead. -/
theorem liftPruning (e : Approx t (sub (replace a k) b))
    (ok : uses k b ≤ 1 ∨ Indivisible a) :
    ∃ c x, Approx c b ∧ Approx x a ∧ uses k c ≤ uses k b ∧
      (Indivisible a → x = a) ∧ Filling t (sub (replace x k) c) := by
  have blank {k b t} (s : ¬ Sol t) :
      ∃ c x, Approx c b ∧ Approx x a ∧ uses k c ≤ uses k b ∧
        (Indivisible a → x = a) ∧ Filling t (sub (replace x k) c) := by
    refine ⟨bot,a,.erase not_sol_bot (by simp),.refl _ _,?_,fun _ => rfl,?_⟩
    · rw [zeroBot]; exact Nat.zero_le _
    · rw [co.fixed]; exact .ofTwin (.erase s (fun _ => not_sol_bot))
  induction b generalizing k t with
  | v i =>
    by_cases s : Sol t
    case neg => exact blank s
    rw [sub] at e
    by_cases h : k = i
    · subst i
      rw [replaceAt] at e
      let r := fun i => i - k
      obtain ⟨l,d⟩ := undoRen (s := r) (fun i => by dsimp [r]; omega) e
      by_cases ind : Indivisible a
      · have w := (ind _ l (Sol.pullRen (d.sol s))).mapRen (fun i => i+k)
        refine ⟨v k,a,.var _,.refl _ _,Nat.le_refl _,fun _ => rfl,?_⟩
        rw [sub,replaceAt]; exact ⟨e,d.eqH.trans w⟩
      exact ⟨v k,ren r t,.var _,l,Nat.le_refl _,fun u => (ind u).elim,
        by rw [sub,replaceAt]; exact .ofTwin d⟩
    obtain ⟨j,f⟩ := replaceOther h
    rw [f] at e
    exact ⟨v i,a,.var _,.refl _ _,Nat.le_refl _,fun _ => rfl,
      by rw [sub,f]; exact ⟨e,variableIndivisible j _ e s⟩⟩
  | lam b ih =>
    rw [sub] at e
    cases e with
    | erase u _ => exact blank u
    | abs p =>
      obtain ⟨c,x,q,d,h,g,l⟩ := ih (k := k+1) p ok
      exact ⟨lam c,x,.abs q,d,h,g,.abs l⟩
  | ap f b ih ik =>
    rw [sub] at e
    cases e with
    | erase u _ => exact blank u
    | app p q =>
      rw [uses] at ok
      obtain ⟨g,x,r,d,h,j,l⟩ := ih p (ok.imp_left (fun _ => by omega))
      obtain ⟨c,y,w,u,m,i,v⟩ := ik q (ok.imp_left (fun _ => by omega))
      by_cases z : uses k g = 0
      · rw [unused z x y] at l
        exact ⟨ap g c,y,.app r w,u,by rw [uses,uses]; omega,i,.app l v⟩
      have eq : sub (replace y k) c = sub (replace x k) c := by
        rcases ok with lt|ind
        · exact unused (by omega) _ _
        rw [j ind,i ind]
      rw [eq] at v
      exact ⟨ap g c,x,.app r w,d,by rw [uses,uses]; omega,j,.app l v⟩

end RangeH.Marks
