import extension.TwoEventOpen
import extension.TwoEventOrder

/- Both original reductions induce further tests on every
   common reduct. Name just one of the starting terms uniquely. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index.Origin
open Tm Frontier TwoEvent.Absorb

variable {x y : L} {a b f l r j t u : Tm} {ps qs : List Contraction} {n : Nat}

private theorem labelUpper (e : Approx a b) (h : x.raw = a) (w : Typed x) :
    ∃ y, Match Eq x y ∧ Typed y ∧ y.raw = b := by
  induction e generalizing x with
  | erase d => exact ⟨_,.erase (h.symm ▸ d),mark.typed 0 _,mark.raw ..⟩
  | var =>
    cases x <;> cases h
    exact ⟨_,.var _ rfl,w,rfl⟩
  | abs _ i =>
    cases x <;> cases h
    obtain ⟨_,g,t,rfl⟩ := i rfl w.2
    exact ⟨_,.abs rfl g,⟨w.1,t⟩,rfl⟩
  | app _ _ i j =>
    cases x <;> cases h
    obtain ⟨_,g,t,rfl⟩ := i rfl w.2.1
    obtain ⟨_,k,d,rfl⟩ := j rfl w.2.2
    exact ⟨_,.app rfl g k,⟨w.1,t,d⟩,rfl⟩

private theorem labelLower (e : Approx a b) (h : y.raw = b) (w : Typed y) :
    ∃ x, Match Eq x y ∧ Typed x ∧ x.raw = a := by
  induction e generalizing y with
  | erase d => exact ⟨_,.erase (by simpa using d),mark.typed 0 _,mark.raw ..⟩
  | var =>
    cases y <;> cases h
    exact ⟨_,.var _ rfl,w,rfl⟩
  | abs _ i =>
    cases y <;> cases h
    obtain ⟨_,g,t,rfl⟩ := i rfl w.2
    exact ⟨_,.abs rfl g,⟨w.1,t⟩,rfl⟩
  | app _ _ i j =>
    cases y <;> cases h
    obtain ⟨_,g,t,rfl⟩ := i rfl w.2.1
    obtain ⟨_,k,d,rfl⟩ := j rfl w.2.2
    exact ⟨_,.app rfl g k,⟨w.1,t,d⟩,rfl⟩

theorem paired (e : Approx a b) (p : Red a l) (q : Red b r) (i : Approx r l)
    (d : Thin a l ∨ Thin b r) : Sync a b ∧ Sync r l := by
  have labels : ∃ x y z t P Q, Match Eq x y ∧ Typed x ∧ Typed y ∧
      x.raw = a ∧ y.raw = b ∧ Trip P x z ∧ Trip Q y t ∧ z.raw = l ∧ t.raw = r ∧
      (Independent P z ∨ Independent Q t) := by
    rcases d with h|h
    · obtain ⟨_,_,c,g,u⟩ := h.independent
      obtain ⟨y,m,t,k⟩ := labelUpper e (mark.raw 0 a) (mark.typed ..)
      obtain ⟨_,_,f,j⟩ := Trip.label q y k
      exact ⟨_,_,_,_,_,_,m,mark.typed ..,t,mark.raw ..,k,c,f,g,j,.inl u⟩
    obtain ⟨_,_,c,g,u⟩ := h.independent
    obtain ⟨x,m,t,k⟩ := labelLower e (mark.raw 0 b) (mark.typed ..)
    obtain ⟨_,_,f,j⟩ := Trip.label p x k
    exact ⟨_,_,_,_,_,_,m,t,mark.typed ..,k,mark.raw ..,f,c,j,g,.inr u⟩
  obtain ⟨_,_,_,_,_,_,m,v,w,rfl,rfl,c,f,rfl,rfl,k⟩ := labels
  exact ⟨one m c f i v w k .source,one m c f i v w k .target⟩

private theorem gainOnJoin (p : Serial t ps u) (w : ¬ Has a b Tm.v n t) (d : Has a b Tm.v n u) :
    ∃ c ∈ ps, Gain a b Tm.v n c := by
  induction p with
  | nil => exact (w d).elim
  | cons c _ j =>
    by_cases h : Has a b Tm.v n c.finish
    · exact ⟨c,List.mem_cons_self ..,w,h⟩
    obtain ⟨_,m,s⟩ := j h d
    exact ⟨_,List.mem_cons_of_mem _ m,s⟩

private theorem copy (p : Serial t ps u) (e : ¬ Thin t u) : CopiesLambda ps := by
  apply Classical.byContradiction
  intro h
  apply e
  refine ⟨_,p,?_⟩
  intro d m
  have k : ¬ (2 ≤ uses 0 d.body ∧ 0 < arity d.arg) := fun a => h ⟨_,m,a⟩
  unfold Light
  omega


/-- One threshold, fixed before choosing the join. Each list out
    of l crosses it and also copies a term containing a lambda.
    No assertion that those two steps are identical. -/
theorem everyJoin (c : Closed f) (p : Red (ap f ident) l)
    (q : Red (ap f (v 0)) r) (i : Approx l r) (d : ¬ H (ap f ident) (ap f bot)) :
    let a := ap f bot
    let b := ap f ident
    ∃ n, Has a b TwoEvent.Absorb.supply n l ∧ (¬ Has a b TwoEvent.Absorb.supply (n+1) l) ∧
      (∀ vs, Serial (ap f (v 0)) vs r → Ordered a b (n+1) vs) ∧
      ∀ j ps qs, Serial l ps j → Serial (inst r ident) qs j →
      CopiesLambda ps ∧ CopiesLambda qs ∧ ∃ v ∈ ps, Gain a b Tm.v (n+1) v := by
  intro a b
  have cl : Closed l := p.bdd ⟨c,ci⟩
  obtain ⟨n,m,k,_,s,h⟩ := commonThreshold c p q i d
  refine ⟨_,m,k,h,?_⟩
  intro j ps qs w z
  have low : Approx l (inst r bot) := by
    have e := i.mapSub (s := push bot Tm.v) (r := push bot Tm.v) (fun _ => .refl _ _)
    rwa [cl.fixed] at e
  have high : Approx (inst r bot) (inst r ident) := (Shape.refl false r).plug (blank _)
  have both : ¬ (Thin l j ∨ Thin (inst r ident) j) := by
    intro m
    have fwd := (paired (approxTrans low high) w.red z.red (.refl _ _) m).1
    have back : Red a (inst r bot) := by
      have b := q.mapSub (s := push bot Tm.v) (fun _ => .refl _)
      rw [sub,c.fixed] at b
      exact b
    exact d (p.eqH.trans ((fwd.interval low high).eqH.trans back.eqH.symm))
  refine ⟨copy w (fun e => both (.inl e)),copy z (fun e => both (.inr e)),gainOnJoin w ?_ ?_⟩
  · have e : TwoEvent.Absorb.Move Tm.v l TwoEvent.Absorb.supply (sub (fun i => v (i+1)) l) := .change _ (fun _ => .refl _)
    rw [cl.fixed] at e
    exact fun v => k (v.move e)
  have e : TwoEvent.Absorb.Move TwoEvent.Absorb.supply r Tm.v (inst r ident) := .change _ (fun _ => by rw [sub_id]; exact .refl _)
  exact ((s.above ident).move e).move (.carry (.red z.red))

end RangeH.Marks.Clock.TwoEvent.History.Index.Origin
