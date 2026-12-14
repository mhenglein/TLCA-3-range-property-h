import extension.Five

/- Compare the original H-classes, before identifying any mutually
   comparable points. A counterexample anywhere suffices at size three. -/
namespace RangeH.Marks
open Tm Guard Frontier Spaced

variable {a b : Tm}

/-- On the chosen path a stable argument stays unchanged modulo H. -/
private theorem walkStable (p : Route) (ha : Stable p a) (k n : Nat) {s x}
    (e : H s (p.state n)) (h : H x a) :
    H (walk s x (List.ofFn (fun i : Fin k => p.bit (n+i.val)))) a := by
  induction k generalizing s x n with
  | zero => simpa [walk] using h
  | succ k ih =>
    have r : H (next s (p.bit n)) (p.state (n+1)) :=
      (H.app (.app e (.refl _)) (.refl _)).trans (p.advance n)
    have t : H (ap (act s (p.bit n)) x) a :=
      (H.app (.app (.app e (.refl _)) (.refl _)) h).trans (ha n)
    rw [List.ofFn_succ]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,walk]
    simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (n+1) r t

/-- Use the two-sided trace lemma for equality. Reflecting comparisons
    in both directions would only give back two comparisons. -/
theorem reflectH (p : Route) (ca : Closed a) (cb : Closed b)
    (sa : Stable p a) (sb : Stable p b) :
    H (ap p.xi a) (ap p.xi b) ↔ H a b := by
  refine ⟨fun h => ?_,fun h => .app (.refl _) h⟩
  obtain ⟨k,e⟩ := Guard.trace p.closed ca cb h p.bit
  have x := walkStable p sa k 0 (.refl _) (.refl _)
  have y := walkStable p sb k 0 (.refl _) (.refl _)
  simp only [Nat.zero_add] at x y
  exact x.symm.trans (e.trans y)

theorem imageH (p : Route) (ca : Closed a) (cb : Closed b) :
    H (ap p.xi (token a)) (ap p.xi (token b)) ↔ H a b := by
  rw [reflectH p (tokenClosed ca) (tokenClosed cb) (fun n => p.keep n _ ca)
    (fun n => p.keep n _ cb)]
  exact ⟨fun h => (readToken ca).symm.trans ((H.app h (.refl _)).trans (readToken cb)),
    fun h => .abs (.app (.refl _) h)⟩

/-- A marked family with n pairwise H-distinct closed tags has n+1
    values. The extra point is the image of bottom. -/
theorem Family.exact {n : Nat} {p : Route} {f : Tm} {l : List (Fin n)} {t : Fin n → Tm}
    (g : Family p l t f) (ct : ∀ i, Closed (t i))
    (sep : ∀ i j, H (t i) (t j) → i = j) : ExactRange f (n+1) := by
  let w : Fin (n+1) → Tm := Fin.cases (ap p.xi bot) (fun i => ap p.xi (token (t i)))
  refine ⟨g.closed,w,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨bot,co,g.bottom⟩
    | succ i => exact g.hit i
  · intro i j ne h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact ne rfl
      | succ j => exact aboveBottom p (ct j) (.eq h.symm)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact aboveBottom p (ct i) (.eq h)
      | succ j => exact ne (congrArg Fin.succ (sep i j ((imageH p (ct i) (ct j)).mp h)))
  · intro x cx
    rcases g.cover x cx with h|⟨i,h⟩
    · exact ⟨0,h⟩
    · exact ⟨i.succ,h⟩

/-- The property in question, on arbitrary terms including open ones. -/
def AntisymmetricH := ∀ a b, Below a b → Below b a → H a b

/-- Join the two reductions of b and copy their extensions outwards.
    The endpoints are reducts of a, with one reduct of b between. -/
theorem sandwich (l : Below a b) (r : Below b a) :
    ∃ x y z, Red a x ∧ Red b y ∧ Red a z ∧ Approx x y ∧ Approx y z := by
  obtain ⟨_,_,u,v,i⟩ := l.directed
  obtain ⟨_,_,s,t,j⟩ := r.directed
  obtain ⟨_,v',s'⟩ := v.join s
  obtain ⟨_,u',i'⟩ := followRight i v'
  obtain ⟨_,t',j'⟩ := followLeft j s'
  exact ⟨_,_,_,u.trans u',v.trans v',t.trans t',i',j'⟩

private theorem unabsH (h : H (lam a) (lam b)) : H a b := by
  obtain ⟨_,_,r,t,e⟩ := h.join
  obtain ⟨_,rfl,u⟩ := splitLam r
  obtain ⟨_,rfl,v⟩ := splitLam t
  refine Join.eqH ⟨_,_,u,v,?_⟩
  cases e with
  | abs k => exact k
  | erase l r => exact .erase (fun h => l (.under h)) (fun e h => r e (.under h))

private theorem bounded (t : Tm) : ∃ n, ∀ m, n ≤ m → Bdd m t := by
  induction t with
  | v i => exact ⟨i+1,fun _ h => h⟩
  | lam _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n,fun m e => h (m+1) (by omega)⟩
  | ap _ _ h k =>
    obtain ⟨n,l⟩ := h
    obtain ⟨m,r⟩ := k
    exact ⟨max n m,fun i e => ⟨l i (by omega),r i (by omega)⟩⟩

theorem closedCriterion : AntisymmetricH ↔
    ∀ a b, Closed a → Closed b → Below a b → Below b a → H a b := by
  refine ⟨fun h a b _ _ => h a b,fun h => ?_⟩
  have aux (n) (a b) (ca : Bdd n a) (cb : Bdd n b) (l : Below a b) (r : Below b a) :
      H a b := by
    induction n generalizing a b with
    | zero => exact h a b ca cb l r
    | succ _ ih => exact unabsH (ih (lam a) (lam b) ca cb (.abs l) (.abs r))
  intro a b
  obtain ⟨n,u⟩ := bounded a
  obtain ⟨m,v⟩ := bounded b
  exact aux (max n m) a b (u _ (by omega)) (v _ (by omega))

/-- Failure is witnessed by two endpoints in one H-class and an
    intermediate structural approximation outside that class. -/
theorem intervalCriterion : AntisymmetricH ↔
    ∀ x y z, Approx x y → Approx y z → H x z → H x y := by
  constructor
  · intro h x y z l r e
    exact h x y (Directed.below ⟨_,_,.refl _,.refl _,l⟩)
      (.trans (Directed.below ⟨_,_,.refl _,.refl _,r⟩) (.eq e.symm))
  · intro h a b l r
    obtain ⟨x,y,z,u,v,w,i,j⟩ := sandwich l r
    exact u.eqH.trans ((h x y z i j (u.eqH.symm.trans w.eqH)).trans v.eqH.symm)

/-- It suffices to consider closed endpoints with BOTH a common
    β-source and a common β-reduct. No H assumption on them is needed. -/
theorem betaCriterion : AntisymmetricH ↔
    ∀ a x y z w, Closed a → Closed y →
      Red a x → Red a z → Red x w → Red z w → Approx x y → Approx y z → H x y := by
  constructor
  · intro h a x y z w _ _ _ _ p q i j
    exact intervalCriterion.mp h x y z i j (p.eqH.trans q.eqH.symm)
  · intro h
    apply closedCriterion.mpr
    intro a b ca cb l r
    obtain ⟨x,y,z,u,v,t,i,j⟩ := sandwich l r
    obtain ⟨w,p,q⟩ := u.join t
    exact u.eqH.trans ((h a x y z w ca (v.bdd cb) u t p q i j).trans v.eqH.symm)

/-- A strict counterexample on closed terms yields a single closed
    program with exactly three H-values on all closed inputs. -/
theorem threeOfPair (ca : Closed a) (cb : Closed b)
    (l : Below a b) (r : Below b a) (ne : ¬ H a b) :
    ∃ f, ExactRange f 3 ∧ ¬ AntisymmetricImage f := by
  let t (i : Fin 2) := if i = 0 then a else b
  have ct (i) : Closed (t i) := by unfold t; split <;> assumption
  have sep (i j) (e : H (t i) (t j)) : i = j := by
    unfold t at e
    split at e <;> split at e
    · exact by omega
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · exact by omega
  obtain ⟨p,f,g⟩ := family (List.ofFn id) (fun _ => by simp; omega) 0 ct
  refine ⟨f,g.exact ct sep,fun h => ?_⟩
  obtain ⟨x,cx,hx⟩ := g.hit 0
  obtain ⟨y,cy,hy⟩ := g.hit 1
  have u := (Below.congr hx hy).mpr ((imageOrder p ca cb).mpr l)
  have v := (Below.congr hy hx).mpr ((imageOrder p cb ca).mpr r)
  exact ne ((imageH p ca cb).mp (hx.symm.trans ((h _ _ cx cy u v).trans hy)))

theorem threeCriterion : AntisymmetricH ↔ ∀ f, ExactRange f 3 → AntisymmetricImage f := by
  refine ⟨fun h _ _ _ _ _ _ => h _ _,fun h => closedCriterion.mpr ?_⟩
  intro a b ca cb l r
  apply Classical.byContradiction
  intro ne
  obtain ⟨f,g,bad⟩ := threeOfPair ca cb l r ne
  exact bad (h f g)

theorem finiteCriterion : AntisymmetricH ↔
    ∀ f n, ExactRange f n → AntisymmetricImage f :=
  ⟨fun h _ _ _ _ _ _ _ => h _ _,fun h => threeCriterion.mpr (fun f => h f 3)⟩

end RangeH.Marks
