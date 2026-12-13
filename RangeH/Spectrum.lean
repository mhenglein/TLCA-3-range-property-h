import RangeH.Doubleton

/- A chain of j tests gives j+1 answers. This implements the multi-copy
idea in Polonsky's Remark 63. No extra assumptions on the classifier. -/
namespace RangeH
namespace Trail
open Tm Guard Code

variable (p : Trail)

def series : Nat → Tm → Tm
  | 0, _ => ident
  | j+1, x => box (ap p.xi (many bot (j+1) x)) (series j (ap x ident))

def threshold : Nat → Nat → Tm
  | 0, _ => ident
  | j+1, 0 => box (ap p.xi ident) (threshold j 0)
  | j+1, k+1 => box (ap p.xi bot) (threshold j k)

def collect (n) := lam (p.series n (v 0))

theorem manyBound {x m} (h : Bdd m x) (j) : Bdd m (many bot j x) := by
  induction j generalizing x with
  | zero => exact h
  | succ _ ih => exact ih (x := ap x bot) ⟨h,embed co m⟩

theorem seriesBound {x m} (h : Bdd m x) (j) : Bdd m (p.series j x) := by
  induction j generalizing x with
  | zero => exact embed ci _
  | succ j ih =>
    exact boxBdd (a := ap p.xi (many bot (j+1) x))
      ⟨embed p.closedXi _,manyBound h _⟩ (ih (x := ap x ident) ⟨h,embed ci _⟩)

theorem seriesSub (s : Env) (j x) : sub s (p.series j x) = p.series j (sub s x) := by
  induction j generalizing x with
  | zero => exact ci.fixed _
  | succ j ih =>
    rw [series,boxSub,sub,p.closedXi.fixed,Config.manySub _ co,ih,sub,ci.fixed]
    rfl

theorem collectRed (j x) : H (ap (p.collect j) x) (p.series j x) := by
  have q := H.beta (p.series j (v 0)) x
  rw [inst,seriesSub] at q
  exact q

theorem seriesCongr {x y} (h : H x y) (j) : H (p.series j x) (p.series j y) := by
  induction j generalizing x y with
  | zero => exact .refl _
  | succ j ih =>
    exact boxCongr (.app (.refl _) (manyCongr h bot (j+1))) (ih (.app h (.refl _)))

theorem allYes (c : p.Complete) {x} (hx : Closed x) (j)
    (e : H (ap p.xi (many bot j x)) (ap p.xi ident)) :
    H (p.series j x) (p.threshold j 0) := by
  induction j generalizing x with
  | zero => exact .refl _
  | succ j ih =>
    refine boxCongr e (ih (x := ap x ident) ⟨hx,ci⟩ ?_)
    let ctx := many bot j (ap x (v 0))
    have eq (t) : inst ctx t = many bot j (ap x t) := by
      unfold ctx inst
      rw [Config.manySub _ co,sub,hx.fixed]
      rfl
    have a : Bdd 1 ctx := manyBound (x := ap x (v 0)) ⟨embed hx 1,Nat.zero_lt_succ _⟩ _
    have b := p.monotone c ctx a
    rw [eq,eq] at b
    exact b e

theorem covers (c : p.Complete) {x} (hx : Closed x) (j) :
    ∃ k, k ≤ j ∧ H (p.series j x) (p.threshold j k) := by
  induction j generalizing x with
  | zero => exact ⟨0,Nat.le_refl _,.refl _⟩
  | succ j ih =>
    rcases p.exhaustive c (manyClosed co hx (j+1)) with h | h
    · exact ⟨0,Nat.zero_le _,p.allYes c hx _ h⟩
    · obtain ⟨k,hk,e⟩ := ih (x := ap x ident) ⟨hx,ci⟩
      exact ⟨k+1,Nat.succ_le_succ hk,boxCongr h e⟩

/-- For a witness y for the tail, λz.z y makes the first test
bottom and then passes y on to the rest. -/
def prepend (y : Tm) := lam (ap (v 0) (wk y))

theorem prependClosed {y} (h : Closed y) : Closed (prepend y) :=
  ⟨Nat.zero_lt_succ _,h.mapRen (r := Nat.succ) (fun _ k => Nat.succ_lt_succ k)⟩

theorem prependRun (y x) : H (ap (prepend y) x) (ap x y) := by
  refine (H.beta _ _).trans ?_
  change H (ap x (inst (wk y) x)) _
  rw [inst_wk]
  exact .refl _

theorem hit (c : p.Complete) (j k) (hk : k ≤ j) :
    ∃ x, Closed x ∧ H (p.series j x) (p.threshold j k) := by
  induction j generalizing k with
  | zero => exact ⟨ident,ci,.refl _⟩
  | succ j ih =>
    cases k with
    | zero =>
      exact ⟨pad (j+1),padClosed _,p.allYes c (padClosed _) _
        (.app (.refl _) (padMany bot (j+1) 0))⟩
    | succ k =>
      obtain ⟨y,hy,r⟩ := ih k (Nat.le_of_succ_le_succ hk)
      have a := (prependRun y bot).trans (H.botApp y)
      have b := (prependRun y ident).trans (H.beta (v 0) y)
      exact ⟨prepend y,prependClosed hy,boxCongr
        (.app (.refl _) ((manyCongr a bot j).trans (manyBot bot j)))
        ((p.seriesCongr b j).trans r)⟩

theorem boxComponents {a b c d} (h : H (box a b) (box c d)) : H a c ∧ H b d :=
  ⟨(projL _ _).eqH.symm.trans ((H.app h (.refl _)).trans (projL _ _).eqH),
   (projR _ _).eqH.symm.trans ((H.app h (.refl _)).trans (projR _ _).eqH)⟩

theorem separate (j k l) (hk : k ≤ j) (hl : l ≤ j)
    (h : H (p.threshold j k) (p.threshold j l)) : k = l := by
  induction j generalizing k l with
  | zero => omega
  | succ j ih =>
    cases k <;> cases l
    · rfl
    · exact (p.distinct (boxComponents h).1).elim
    · exact (p.distinct (boxComponents h).1.symm).elim
    · exact congrArg Nat.succ (ih _ _ (Nat.le_of_succ_le_succ hk)
        (Nat.le_of_succ_le_succ hl) (boxComponents h).2)

theorem spectrum (c : p.Complete) (j) : ExactRange (p.collect j) (j+1) := by
  refine ⟨p.seriesBound (x := v 0) (m := 1) (Nat.zero_lt_succ _) j,
    fun i => p.threshold j i.val,?_,?_,?_⟩
  · intro i
    obtain ⟨x,hx,h⟩ := p.hit c j i.val (Nat.le_of_lt_succ i.isLt)
    exact ⟨x,hx,(p.collectRed j x).trans h⟩
  · intro i l ne e
    exact ne (Fin.ext (p.separate j _ _ (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ l.isLt) e))
  · intro x hx
    obtain ⟨k,hk,h⟩ := p.covers c hx j
    exact ⟨⟨k,Nat.lt_succ_of_le hk⟩,(p.collectRed j x).trans h⟩

end Trail

theorem finiteSpectrum (n : Nat) : (∃ f, ExactRange f n) ↔ 0 < n := by
  cases n with
  | zero =>
    constructor
    · rintro ⟨f,h⟩; exact (noEmptyRange f h).elim
    · intro h; omega
  | succ n =>
    obtain ⟨p,c,_⟩ := concreteTrail
    exact ⟨fun _ => Nat.zero_lt_succ _,fun _ => ⟨p.collect n,p.spectrum c n⟩⟩

end RangeH
