import extension.TwoEventMinimum

/- Lexicographic descent for beta reduction on live syntax. A spine
   here follows bodies and operators. Each live argument starts a new
   spine. The vector has exactly one entry per live variable leaf. -/
namespace RangeH.Marks.Clock.TwoEvent.Minimum
open Tm Frontier

variable {a b m t u x y z f g : Tm}

open Classical in
noncomputable def work (t : Tm) : Nat := if h : Sol t then h.toN.choose else 0

private theorem measured (h : Sol t) : EvalN t [] (work t) := by
  rw [work,dif_pos h]
  exact h.toN.choose_spec

private theorem unique {xs n k} (p : EvalN t xs n) (q : EvalN t xs k) : n = k := by
  induction p generalizing k with
  | var => cases q; rfl
  | app _ i => cases q with | app h => exact congrArg Nat.succ (i h)
  | pop _ i => cases q with | pop h => exact congrArg Nat.succ (i h)
  | under _ i => cases q with | under h => exact congrArg Nat.succ (i h)

private theorem workLe (p : Red t u) (s : Sol t) : work u ≤ work t := by
  obtain ⟨_,l,q⟩ := (measured s).red p
  rwa [unique (measured (s.fwd p)) q]

open Classical in
private noncomputable def inner : Tm → List Nat
  | v _ => []
  | lam b => inner b
  | ap f x => if Sol (ap f x) then inner f ++
      (if Sol x then work x :: inner x else []) else []

open Classical in
noncomputable def charges (t) := if Sol t then work t :: inner t else []

private theorem innerApp (h : Sol (ap f x)) : inner (ap f x) = inner f ++ charges x := by
  rw [inner,if_pos h,charges]

private theorem innerSize (s : Sol t) : (inner t).length + 1 = mass 0 t := by
  induction t with
  | v => rfl
  | lam t i =>
    rw [inner,mass,if_pos s,Nat.add_zero]
    cases s with | under h => exact i h
  | ap f x i j =>
    rw [innerApp s,List.length_append,mass,if_pos s,charges]
    have := i s.left
    split
    · rename_i h
      have := j h
      rw [List.length_cons]
      omega
    · rename_i h
      rw [massZero.mpr h,List.length_nil]
      omega

theorem charges_length (t) : (charges t).length = mass 0 t := by
  rw [charges]
  split
  · rename_i s; exact innerSize s
  · rename_i s; exact (massZero.mpr s).symm

/- A contraction on this spine saves two transitions even when a
   surrounding binder later receives a nontrivial argument. -/
private def Head (t u : Tm) := ∀ (σ : Env) ⦃xs n⦄, EvalN (sub σ t) xs n →
  ∃ k, k < n ∧ EvalN (sub σ u) xs k

private theorem first (b x) : Head (ap (lam b) x) (inst b x) := by
  intro σ xs n h
  rw [sub,sub] at h
  rw [sub_inst]
  cases h with | app h =>
    cases h with | pop h => exact ⟨_,by omega,h⟩

private theorem Head.left (p : Head f g) (x) : Head (ap f x) (ap g x) := by
  intro σ xs n h
  rw [sub] at h ⊢
  cases h with | app h =>
    obtain ⟨_,l,q⟩ := p σ h
    exact ⟨_,Nat.succ_lt_succ l,.app q⟩

private theorem Head.abs (p : Head t u) : Head (lam t) (lam u) := by
  intro σ xs n h
  rw [sub] at h ⊢
  cases h with
  | under h =>
    obtain ⟨_,l,q⟩ := p (up σ) h
    exact ⟨_,Nat.succ_lt_succ l,.under q⟩
  | @pop _ x _ _ h =>
    rw [inst_up] at h
    obtain ⟨_,l,q⟩ := p (push x σ) h
    rw [← inst_up] at q
    exact ⟨_,Nat.succ_lt_succ l,.pop q⟩

private theorem Head.lt (p : Head t u) (r : Red t u) (s : Sol t) : work u < work t := by
  have k := @p v [] (work t)
  rw [sub_id,sub_id] at k
  obtain ⟨_,l,q⟩ := k (measured s)
  rwa [unique (measured (s.fwd r)) q]

private def Drops (l r : List Nat) := ∀ w : List Nat, r ++ w < l ++ w

private def Change (x y : Tm) :=
  Head x y ∨ Drops (inner x) (inner y) ∨ (Twin x y ∧ inner x = inner y)

private theorem Change.result (p : Change x y) (r : Red x y) :
    Drops (charges x) (charges y) ∨ (Twin x y ∧ charges x = charges y) := by
  by_cases s : Sol x
  · rw [charges,charges,if_pos s,if_pos (s.fwd r)]
    rcases Nat.lt_or_eq_of_le (workLe r s) with l|l
    · exact .inl fun _ => List.Lex.rel l
    rw [l]
    rcases p with h|k|⟨e,i⟩
    · exact (Nat.ne_of_lt (h.lt r s) l).elim
    · exact .inl fun w => List.Lex.cons (k w)
    exact .inr ⟨e,by rw [i]⟩
  have h : ¬ Sol y := fun e => s (e.back r)
  exact .inr ⟨.erase s (fun _ => h),by rw [charges,charges,if_neg s,if_neg h]⟩

private theorem deadApp (s : ¬ Sol (ap f x)) (r : Red (ap f x) (ap g y)) :
    Change (ap f x) (ap g y) := by
  have h : ¬ Sol (ap g y) := fun e => s (e.back r)
  exact .inr (.inr ⟨.erase s (fun _ => h),by rw [inner,inner,if_neg s,if_neg h]⟩)

private theorem inContext (b x) (c : Context) :
    Change (c.atTerm (ap (lam b) x)) (c.atTerm (inst b x)) := by
  induction c with
  | hole => exact .inl (first _ _)
  | abs c i =>
    rcases i with h|l|⟨e,d⟩
    · exact .inl h.abs
    · exact .inr (.inl l)
    exact .inr (.inr ⟨.abs e,d⟩)
  | left c a i =>
    have r := (c.red (Red.beta b x)).ap (.refl a)
    rw [Context.atTerm,Context.atTerm]
    by_cases s : Sol (ap (c.atTerm (ap (lam b) x)) a)
    · unfold Change
      rw [innerApp s,innerApp (s.fwd r)]
      rcases i with h|l|⟨e,d⟩
      · exact .inl (h.left _)
      · exact .inr (.inl (by intro w; rw [List.append_assoc,List.append_assoc]; exact l _))
      exact .inr (.inr ⟨.app e (.refl _ _),by rw [d]⟩)
    exact deadApp s r
  | right a c i =>
    have r := c.red (Red.beta b x)
    rw [Context.atTerm,Context.atTerm]
    by_cases s : Sol (ap a (c.atTerm (ap (lam b) x)))
    · unfold Change
      rw [innerApp s,innerApp (s.fwd r.apR)]
      rcases i.result r with l|⟨e,d⟩
      · exact .inr (.inl (by
          intro w; rw [List.append_assoc,List.append_assoc]; exact List.append_left_lt (l w)))
      exact .inr (.inr ⟨.app (.refl _ _) e,by rw [d]⟩)
    exact deadApp s r.apR

/-- Distinct live reducts strictly decrease a lexicographic vector.
    Its length can increase, even without bound. -/
theorem charges_red (p : Red t u) : charges u < charges t ∨ (Twin t u ∧ charges t = charges u) := by
  obtain ⟨_,r⟩ := serialExists p
  clear p
  induction r with
  | nil => exact .inr ⟨.refl _ _,rfl⟩
  | cons k _ i =>
    have h : Change k.start k.finish := inContext _ _ _
    rcases h.result k.red with l|⟨e,d⟩
    · have q : charges k.finish < charges k.start := by simpa using l []
      rcases i with j|⟨_,w⟩
      · exact .inl (List.lt_trans j q)
      exact .inl (w ▸ q)
    rcases i with j|⟨f,w⟩
    · exact .inl (d.symm ▸ j)
    exact .inr ⟨e.trans f,d.trans w⟩

private theorem chooseNat {α : Type} (cost : α → Nat) (P : α → Prop) {a} (k : P a) :
    ∃ x, P x ∧ ∀ y, P y → cost x ≤ cost y := by
  generalize e : cost a = n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases g : ∀ y, P y → cost a ≤ cost y
    · exact ⟨a,k,g⟩
    apply Classical.byContradiction
    intro d
    exact g fun y h => Nat.le_of_not_lt fun l => d (ih _ (e ▸ l : cost y < n) h rfl)

private theorem chooseList (n : Nat) (P : List Nat → Prop) {l} (k : P l)
    (width : ∀ r, P r → r.length ≤ n) :
    ∃ r, P r ∧ ∀ s, P s → ¬ s < r := by
  induction n generalizing P l with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (width _ k))
    subst l
    exact ⟨[],k,by simp⟩
  | succ n ih =>
    by_cases empty : P []
    · exact ⟨[],empty,by simp⟩
    obtain ⟨a,t,rfl⟩ : ∃ a t, l = a :: t := by cases l <;> simp_all
    obtain ⟨h,⟨w,hw⟩,lowest⟩ := chooseNat id (fun i => ∃ t, P (i::t)) (a := a) ⟨t,k⟩
    obtain ⟨r,p,e⟩ := ih (fun t => P (h::t)) hw (fun s y =>
      Nat.le_of_succ_le_succ (width _ y))
    refine ⟨_,p,?_⟩
    intro s v lt
    cases s with
    | nil => exact empty v
    | cons g q =>
      rcases List.cons_lt_cons_iff.mp lt with l|⟨rfl,l⟩
      · exact Nat.not_lt_of_ge (lowest g ⟨q,v⟩) l
      exact e q v l

private theorem leavesLe (c t) : mass 0 t ≤ mass c t := by
  induction t with
  | v => exact Nat.le_refl _
  | lam => rw [mass,mass]; split <;> omega
  | ap => rw [mass,mass]; split <;> omega

/-- For any nonempty reduction-closed family there is a minimum
    whose every reduct changing live syntax strictly increases cost. -/
theorem chooseRising (c) (P : Tm → Prop) (start : P t)
    (closed : ∀ x y, P x → Red x y → P y) :
    ∃ x, P x ∧ (∀ y, P y → mass c x ≤ mass c y) ∧ Rises c x := by
  obtain ⟨a,k,low⟩ := chooseNat (mass c) P start
  let Q (r : List Nat) := ∃ y, P y ∧ mass c y ≤ mass c a ∧ r = charges y
  have width : ∀ r, Q r → r.length ≤ mass c a := by
    rintro _ ⟨y,_,e,rfl⟩
    rw [charges_length]
    exact Nat.le_trans (leavesLe _ _) e
  obtain ⟨_,⟨x,h,u,rfl⟩,min⟩ := chooseList _ Q (l := charges a) ⟨a,k,Nat.le_refl _,rfl⟩ width
  refine ⟨x,h,fun y w => Nat.le_trans u (low y w),?_⟩
  intro y p e
  exact ((charges_red p).resolve_left (min _ ⟨y,closed _ _ h p,Nat.le_trans e u,rfl⟩)).1

/-- Minimize inside a specified class, without changing either
    member of a mutual comparison up to ℋ. -/
theorem representative (c t) : ∃ x, H t x ∧ (∀ y, H t y → mass c x ≤ mass c y) ∧ Rises c x :=
  chooseRising c (H t) (H.refl t) (fun _ _ h r => h.trans r.eqH)

theorem obstruction (c : Nat) (forward : Bool) (failure : ¬ FixedOperator.Test forward) :
    ∃ a C f x, Slot C ∧ Rigid x ∧ Bad a (C (ap f bot)) (C (ap f x)) ∧
      Least c (C (ap f x)) ∧ Rises c (C (ap f x)) ∧ Support (C (ap f x)) (C (ap f x)) ∧
      (∀ y, H x y → mass c x ≤ mass c y) := by
  obtain ⟨a,m,t,b,_⟩ := existsLeast c (fun p => failure ((FixedOperator.criterion forward).mp p))
  let P (t) := ∃ a m, Bad a m t
  have closed : ∀ x y, P x → Red x y → P y := by
    rintro _ _ ⟨_,_,g⟩ r
    obtain ⟨_,_,_,_,u⟩ := g.reduct r
    exact ⟨_,_,u⟩
  obtain ⟨u,⟨a,m,g⟩,l,d⟩ := chooseRising c P (t := t) ⟨a,m,b⟩ closed
  have v : Least c u := fun x y z w => l z ⟨x,y,w⟩
  obtain ⟨m,b,k⟩ := raiseMiddle g v
  obtain ⟨C,f,x,s,rfl,e,w⟩ := k.single b.live
  have h : Bad a (C (ap f bot)) (C (ap f x)) :=
    ⟨approxTrans b.first (forgetTwin e),s.approx (.app (.refl _ _) (blank _)),b.equal,
      fun y => b.different (y.trans e.eqH.symm)⟩
  exact ⟨_,_,_,_,s,w,h,v,d,v.support h,
    fun _ eq => Least.argument (C := fun z => C (ap f z)) v h (s.compose (.right f .hole)) eq⟩

private theorem counted (k : Nat) (t) : occurrences k t ≤ mass 0 t := by
  induction t generalizing k with
  | v => rw [occurrences,mass]; split <;> omega
  | lam _ i =>
    have := i (k+1)
    rw [occurrences,mass]; split <;> omega
  | ap _ _ i j =>
    have := i k
    have := j k
    rw [occurrences,mass]; split <;> omega

private theorem smallPar (r : Rises 0 t) (l : mass 0 t < 5) (p : Par t u) : Twin t u := by
  by_cases s : Sol t
  case neg => exact .erase s (fun _ h => s (h.back p.red))
  induction p with
  | var => exact .var _
  | @lam b d p i =>
    rw [mass,if_pos s] at l
    have w : Present lam b := by
      intro e
      apply not_sol_bot
      have k : Sol (lam bot) := e.flip.sol s
      cases k with | under h => exact h
    cases s with | under k =>
    exact .abs (i (r.localRise (.abs .hole) w) (by omega) k)
  | @ap f g x y p q i j =>
    rw [mass,if_pos s] at l
    have w : Present (fun h => ap h x) f := fun e => not_sol_bot (e.flip.sol s).left
    have left := i (r.localRise (C := fun z => ap z x) (.left .hole x) w) (by omega) s.left
    by_cases d : Sol x
    · have k : Present (ap f) x := by
        intro e
        have live := e.flip.sol s
        cases e with
        | erase h => exact h live
        | app _ a => exact not_sol_bot ((Twin.flip a).sol d)
      exact .app left (j (r.localRise (.right f .hole) k) (by omega) d)
    exact .app left (.erase d (fun _ h => d (h.back q.red)))
  | @beta b _ x _ _ _ _ _ =>
    have h := (r.leaves s).2.2
    have := counted 0 b
    rw [mass,if_pos s,mass,if_pos s.left] at l
    omega

private theorem smallRed (r : Rises 0 t) (l : mass 0 t < 5) (p : Red t u) : Twin t u := by
  induction p with
  | refl => exact .refl _ _
  | @step t y u p _ i =>
    have h := smallPar r l p
    have e := (compareMass 0 (forgetTwin h.flip)).elim Nat.le_of_lt (fun k => Nat.le_of_eq k.1)
    have j : Rises 0 y := fun _ g d =>
      h.flip.trans (r (p.red.trans g) (Nat.le_trans d e))
    exact h.trans (i j (by omega))

/-- Four live leaves cannot carry a strict mutual comparison, even
    when every term and the opposite class are allowed to be open. -/
theorem fiveLeaves (h : Tied t) : 5 ≤ mass 0 t := by
  obtain ⟨x,e,l,r⟩ := representative 0 t
  have k := l _ (.refl _)
  apply Nat.le_of_not_lt
  intro w
  have d : mass 0 x < 5 := by omega
  obtain ⟨_,a,b,n⟩ := h.congr e
  obtain ⟨_,_,_,p,q,s,g,j⟩ := sandwich a b
  have m := twinInterval g j ((smallRed r d p).flip.trans (smallRed r d s))
  exact n (p.eqH.trans (m.eqH.trans q.eqH.symm))

/-- The lower end already requires five live leaves. Each of the two
    proper structural enlargements must add at least one. -/
theorem Bad.seven (h : Bad a m t) : 5 ≤ mass 0 a ∧ 6 ≤ mass 0 m ∧ 7 ≤ mass 0 t := by
  have w : Tied a :=
    ⟨m,Directed.below ⟨_,_,.refl _,.refl _,h.first⟩,
     (Directed.below ⟨_,_,.refl _,.refl _,h.last⟩).trans (.eq h.equal.symm),h.different⟩
  have := fiveLeaves w
  have e := (compareMass 0 h.first).resolve_right (fun k => h.different k.2.eqH)
  have d := (compareMass 0 h.last).resolve_right (fun k =>
    h.different (h.equal.trans k.2.eqH.symm))
  omega

open FixedOperator in
/-- Once both sides and the middle have exposed their binders, these
    are bounds on the individual bodies in the two-event test. -/
theorem exposedSize {forward : Bool}
    (events : if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a))
    (p : Red a (lam x)) (q : Red b (lam y)) (g : Red z (lam u))
    (i : Approx x u) (j : Approx u y) (ne : ¬ H (ap D a) (ap D z)) :
    5 ≤ mass 0 x ∧ 6 ≤ mass 0 u ∧ 7 ≤ mass 0 y := by
  have expose {a b} (r : Red a (lam b)) : H (ap D a) (inst b ident) :=
    (H.beta (ap (v 0) ident) a).trans (r.apL.eqH.trans (H.beta _ _))
  have e : H (ap D a) (ap D b) := by
    cases forward with
    | true => exact events.red.eqH
    | false => exact events.red.eqH.symm
  have w : Bad (inst x ident) (inst u ident) (inst y ident) :=
    ⟨i.plug (.refl _ _),j.plug (.refl _ _),(expose p).symm.trans (e.trans (expose q)),
      fun h => ne ((expose p).trans (h.trans (expose g).symm))⟩
  exact ⟨Nat.le_trans w.seven.1 (supplyIdentity x),
    Nat.le_trans w.seven.2.1 (supplyIdentity u),Nat.le_trans w.seven.2.2 (supplyIdentity y)⟩

end RangeH.Marks.Clock.TwoEvent.Minimum
