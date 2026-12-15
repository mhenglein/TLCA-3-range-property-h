import extension.TwoEventOnset

/- Count the same colour first under either interpretation. On
   one fixed list the crossing for I comes no later than that for Ω. -/
namespace RangeH.Marks.Clock.TwoEvent.Absorb
open Tm Frontier

variable {a b f t u x y r l : Tm} {s q : Env} {n : Nat}
  {p : Contraction} {ps : List Contraction}

def Has (a b : Tm) (s : Env) (n : Nat) (t : Tm) :=
  ∃ u, Approx u t ∧ Chain a b s n u

theorem Has.move (k : Has a b s n t) (e : Move s t q u) : Has a b q n u := by
  obtain ⟨_,l,d⟩ := k
  obtain ⟨_,v,g⟩ := e.down l
  exact ⟨_,g,d.move v⟩

theorem Has.under (k : Has a b s n t) (e : Approx t u) : Has a b s n u := by
  obtain ⟨_,l,d⟩ := k
  exact ⟨_,approxTrans l e,d⟩

theorem Has.above (k : Has a b zero n t) (v : Tm) : Has a b (push v Tm.v) n t := by
  have c : Move zero t (push v Tm.v) (sub (set bot) t) := by
    apply Move.change
    intro i
    cases i with
    | zero => change H bot (sub _ bot); rw [co.fixed]; exact .refl _
    | succ => exact .refl _
  apply (k.move c).under
  have w := (Shape.refl false t).mapSub (s := set bot) (r := Tm.v) (by
    intro i; cases i; exact blank _; exact .var _)
  rwa [sub_id] at w

theorem Has.read (c : Closed t) (k : Has a b supply n t) : Has a b zero n t := by
  have w : Move supply t zero (sub (set ident) t) := by
    apply Move.change
    intro i
    cases i <;> exact .refl _
  rw [c.fixed] at w
  exact k.move w

theorem most (k : ¬ H a b) (i : Has a b s 0 x) :
    ∃ n, Has a b s n x ∧ ¬ Has a b s (n+1) x := by
  have finite (n) (h : Has a b s n x) : 2*n ≤ liveSize x := by
    obtain ⟨_,u,v⟩ := h
    have := v.bound k
    rcases liveCompare u with e|⟨e,_⟩ <;> omega
  have aux (m n) (l : liveSize x ≤ n+m) (j : Has a b s n x) :
      ∃ n, Has a b s n x ∧ ¬ Has a b s (n+1) x := by
    induction m generalizing n with
    | zero => exact ⟨_,j,fun h => by have := finite _ h; omega⟩
    | succ m r =>
      by_cases h : Has a b s (n+1) x
      · exact r _ (by omega) h
      exact ⟨_,j,h⟩
  exact aux (liveSize x) 0 (by omega) i

def Gain (a b : Tm) (s : Env) (n : Nat) (p : Contraction) :=
  (¬ Has a b s n p.start) ∧ Has a b s n p.finish

theorem Gain.conflict (g : Gain a b s n p) :
    2 ≤ uses 0 p.body ∧ Split (localAt p.ctx s) p.arg ∧
      Split (localAt p.ctx s) (inst p.body p.arg) ∧ Split s p.finish ∧
        ¬ Move s p.finish s p.start :=
  irreversibility fun e => g.1 (g.2.move e)

def Ordered (a b : Tm) (n : Nat) (ps : List Contraction) :=
  (∃ c ∈ ps, Gain a b supply n c ∧ Gain a b zero n c) ∨
  ∃ i c j d k, ps = i ++ (c :: (j ++ (d :: k))) ∧
    Gain a b supply n c ∧ Gain a b zero n d

private theorem reach (e : Serial x ps y) (l : ¬ Has a b s n x) (r : Has a b s n y) :
    ∃ c ∈ ps, Gain a b s n c := by
  induction e with
  | nil => exact (l r).elim
  | cons c _ i =>
    by_cases h : Has a b s n c.finish
    · exact ⟨_,List.mem_cons_self,l,h⟩
    obtain ⟨_,x,y⟩ := i h r
    exact ⟨_,List.mem_cons_of_mem _ x,y⟩

theorem ordered (e : Serial x ps y) (l : ¬ Has a b supply n x) (r : Has a b zero n y) :
    Ordered a b n ps := by
  induction e with
  | nil => exact (l (r.above ident)).elim
  | @cons c ps _ t i =>
    by_cases h : Has a b supply n c.finish
    · by_cases w : Has a b zero n c.finish
      · exact .inl ⟨_,List.mem_cons_self,⟨l,h⟩,fun v => l (v.above ident),w⟩
      obtain ⟨d,z,v⟩ := reach t w r
      obtain ⟨j,k,rfl⟩ := List.append_of_mem z
      exact .inr ⟨[],_,_,_,_,rfl,⟨l,h⟩,v⟩
    rcases i h r with ⟨_,q,o⟩|⟨j,d,k,f,u,rfl,p,v⟩
    · exact .inl ⟨_,List.mem_cons_of_mem _ q,o⟩
    exact .inr ⟨c::j,_,_,_,_,rfl,p,v⟩

theorem commonThreshold (c : Closed f) (p : Red (ap f ident) l) (q : Red (ap f (v 0)) r)
    (i : Approx l r) (d : ¬ H (ap f ident) (ap f bot)) :
    let a := ap f bot
    let b := ap f ident
    ∃ n, Has a b supply n l ∧ (¬ Has a b supply (n+1) l) ∧
      (¬ Has a b supply (n+1) (ap f (v 0))) ∧ Has a b zero (n+1) r ∧
      ∀ ps, Serial (ap f (v 0)) ps r → Ordered a b (n+1) ps := by
  intro a b
  have cl : Closed l := p.bdd ⟨c,ci⟩
  have m : Move supply (ap f (v 0)) supply l :=
    (Move.app (.carry (.red (.refl _))) (.atom (Atom.var _ 0) (y := ident) (.refl _))).trans
      (.carry (.red p))
  have init : Has a b supply 0 l := by
    apply Has.move _ m
    exact ⟨ap f bot,.app (.refl _ _) (blank _),
      .start (by rw [(show Closed (ap f bot) from ⟨c,co⟩).fixed]; exact .refl _)⟩
  obtain ⟨n,k,j⟩ := most (a := a) (b := b) (fun h => d h.symm) init
  have no : ¬ Has a b supply (n+1) (ap f (v 0)) := fun h => j (h.move m)
  have h : Has a b zero (n+1) r := by
    obtain ⟨_,w,v⟩ := k.read cl
    have g : H (sub zero r) a := by
      have u := q.eqH.uniform zero
      rw [sub,c.fixed] at u
      exact u.symm
    exact ⟨_,.refl _ _,.pair v w (by rw [cl.fixed]; exact p.eqH.symm) i g⟩
  exact ⟨n,k,j,no,h,fun _ t => ordered t no h⟩

theorem cut (c : Closed f) (p : Red (ap f ident) l) (q : Red (ap f (v 0)) r)
    (i : Approx l r) (a : Move supply t supply (ap f (v 0)))
    (b : Move zero r zero t) : H (ap f ident) (ap f bot) := by
  apply Classical.byContradiction
  intro d
  obtain ⟨_,_,_,w,h,_⟩ := commonThreshold c p q i d
  exact w (((h.move b).above ident).move a)

end RangeH.Marks.Clock.TwoEvent.Absorb
