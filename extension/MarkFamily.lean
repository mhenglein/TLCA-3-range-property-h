import extension.MarkOrder

/- An exact range with one value for each supplied tag, plus a fresh
   least value. Tags are passed inside a Church tuple. -/
namespace RangeH.Marks
open Tm Guard Code Frontier

variable {α : Type}

theorem nameAll (a : α) (l : List α) : ∃ f : Nat → α, ∀ b, b ∈ l → ∃ i, f i = b := by
  induction l with
  | nil => exact ⟨fun _ => a,fun b h => by cases h⟩
  | cons b l ih =>
    obtain ⟨f,h⟩ := ih
    refine ⟨fun i => match i with | 0 => b | n+1 => f n, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl|mem
    · exact ⟨0,rfl⟩
    · obtain ⟨i,hi⟩ := h c mem
      exact ⟨i+1,hi⟩

theorem tupleSub (s : Env) (l : List α) (w : α → Tm) :
    sub s (tuple l w) = tuple l (fun i => sub s (w i)) := by
  induction l with
  | nil => exact ci.fixed s
  | cons a l ih => rw [tuple,boxSub,ih,tuple]

def package (l : List α) (t : α → Tm) (x : Tm) :=
  lam (ap (wk x) (tuple l (fun a => label (t a))))

theorem packageClosed {t : α → Tm} (ct : ∀ a, Closed (t a)) {x} (cx : Closed x)
    (l : List α) : Closed (package l t x) := by
  refine ⟨cx.mapRen (fun i k => by omega),?_⟩
  induction l with
  | nil => exact embed ci 1
  | cons a l ih =>
    exact boxBdd (a := label (t a)) (b := tuple l (fun i => label (t i)))
      ⟨Nat.zero_lt_succ _,embed (ct a) _⟩ ih

theorem packageProgram {t : α → Tm} (ct : ∀ a, Closed (t a)) (l : List α) :
    C id (package l t) := by
  refine ⟨lam (package l t (v 0)),?_,?_⟩
  · refine ⟨Nat.lt_succ_self 1,?_⟩
    have h := (show Bdd 1 (ap (wk ident) (tuple l (fun i => label (t i)))) from
      packageClosed ct ci l).2
    simpa only [ren_id] using h.mapRen (r := id) (m := 2) (fun _ hi => Nat.lt_succ_of_lt hi)
  intro i
  refine (Red.beta _ _).trans ?_
  unfold package inst
  rw [sub,sub,sub_wk,tupleSub]
  simp only [label,sub,(ct _).fixed]
  exact Red.refl _

theorem packageMarked (l : List α) (full : ∀ a, a ∈ l) (a : α)
    {t : α → Tm} {x} (cx : Closed x) :
    ∃ T : Env, (∀ i, ∃ a, T i = t a) ∧ Marked T (package l t x) := by
  obtain ⟨f,h⟩ := nameAll a l
  let i := fun b => Classical.choose (h b (full b))
  have hi (b) : f (i b) = b := Classical.choose_spec (h b (full b))
  let T := fun j => t (f j)
  refine ⟨T,fun j => ⟨f j,rfl⟩,ap x (tuple l (fun b => v (i b))),?_⟩
  unfold package tagged wk
  rw [cx.weak,sub,cx.fixed,tupleSub]
  simp only [sub,T,hi]
  exact .refl _

theorem packageBot (l : List α) (t : α → Tm) : H (package l t bot) bot := by
  unfold package wk
  rw [co.weak]
  exact (H.abs (H.botApp _)).trans absBot

theorem packageHit {l : List α} {a} (ha : a ∈ l) (t : α → Tm) :
    ∃ x, Closed x ∧ H (package l t x) (token (t a)) := by
  obtain ⟨x,h,r⟩ := selector ha
  refine ⟨x,h,?_⟩
  unfold package wk
  rw [h.weak]
  exact .abs (r (fun b => label (t b))).eqH

/-- Uniform selection from any finite nonempty family of closed tags. -/
structure Family (p : Route) (l : List α) (t : α → Tm) (f : Tm) : Prop where
  closed : Closed f
  run : ∀ x, Red (ap f x) (ap p.xi (package l t x))
  bottom : H (ap f bot) (ap p.xi bot)
  hit : ∀ a, ∃ x, Closed x ∧ H (ap f x) (ap p.xi (token (t a)))
  cover : ∀ x, Closed x → H (ap f x) (ap p.xi bot) ∨
    ∃ a, H (ap f x) (ap p.xi (token (t a)))

theorem family (l : List α) (full : ∀ a, a ∈ l) (a : α)
    {t : α → Tm} (ct : ∀ a, Closed (t a)) : ∃ p f, Family p l t f := by
  obtain ⟨w⟩ := compile (e := Code.enumeration) Code.enumProgram
  obtain ⟨f,hf,r⟩ := (C.lit w.route.closedXi).app (packageProgram ct l)
  refine ⟨w.route,f,hf,r,(r bot).eqH.trans (.app (.refl _) (packageBot _ _)),?_,?_⟩
  · intro b
    obtain ⟨x,cx,h⟩ := packageHit (full b) t
    exact ⟨x,cx,(r x).eqH.trans (.app (.refl _) h)⟩
  intro x cx
  obtain ⟨T,valid,m⟩ := packageMarked (t := t) l full a cx
  have tc (i) : Closed (T i) := by
    obtain ⟨j,h⟩ := valid i
    rw [h]
    exact ct j
  rcases w.exhaustive tc (packageClosed ct cx l) m with h|⟨i,h⟩
  · exact .inl ((r x).eqH.trans h)
  obtain ⟨j,eq⟩ := valid i
  rw [eq] at h
  exact .inr ⟨j,(r x).eqH.trans h⟩

end RangeH.Marks
