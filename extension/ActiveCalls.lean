import extension.InnerChain

/- Read the same selected positions in both runs. Either the
   middle call has a used binder after exposing its operator,
   or every selected operator itself takes a step. -/
namespace RangeH.Marks.Clock
open L Frontier Events

def ActiveRun (k : Nat) (t : Tm) (p : Nat → Nat) (s : Nat → Tm) :=
  ProperRun (k+k) t p s ∧
    (Uses (s k) ∨ ∀ i, i ≤ k+k → Inner (s i))

def ActiveWitness (c : Aim) (k : Nat) (x y : Tm) :=
  ∃ u v a b p s t, Inside x u ∧ Inside y v ∧ Approx u v ∧
    Red u a ∧ Red v b ∧ Approx b a ∧ (¬ c.agrees u v a b) ∧ Sol u ∧
    Sequence (k+k) u v p s t ∧ ActiveRun k u p s ∧ ProperRun (k+k) v p t

namespace Events

variable {x y a b : L} {k d n : Nat} {rs ps : List Rank} {c : Aim}

theorem activeAt (h : Link Eq x y) (s : Sol x.raw)
    (p : Flow n x a) (q : Flow n y b) (r : Link (Spread d) b a)
    (u : Run x rs) (v : Run b ps) (hk : 0 < k)
    (stop : NoCut n d ps.length x y a b
      (fun i => i ≤ rs.length ∧ AccessibleAt (n+k*(d+d)) x i)) :
    ∃ w g j, Sequence (k+k) x.raw y.raw w g j ∧
      ActiveRun k x.raw w g ∧ ProperRun (k+k) y.raw w j := by
  have t := (h.raw.sol s).fwd q.raw
  obtain ⟨_,e,o⟩ := r.run (spreadStable d) t v
  obtain ⟨f,l⟩ := projection p u e
  obtain ⟨g,z⟩ := projection q (h.equalRun s u) v
  rw [← ends o] at l
  obtain ⟨i,lt,big,reach,ni,which⟩ := first h s u p q r.skew v stop (chooseUse u s _)
  have along (j) (l : j < ps.length) := compare (spreadStable d) r t v (Nat.le_of_lt l)
  have neq (j) (j' : j < ps.length) (ef : f j = i) (eg : g j = i) : False := by
    have a := l.split _ j'
    have b := z.split _ j'
    rw [ef] at a
    rw [eg] at b
    exact stop _ _ (Nat.le_of_lt j') reach a b (along _ j').1.skew
  obtain ⟨w,chain,rfl⟩ := centredShift h s u l z (fun j j' => (along _ j').2 j') lt big neq
  have seq : Sequence (k+k) x.raw y.raw w (fun j => (state x (w j)).raw)
      (fun j => (state y (w j)).raw) := by
    have eq : k+k = k+k-1+1 := by omega
    rw [eq] at chain ⊢
    exact readOff h s u l z r.skew t v chain
  obtain ⟨c,e⟩ := seq.proper s ⟨k,by omega,ni⟩
  refine ⟨_,_,_,seq,⟨c,?_⟩,e⟩
  rcases which with g|g
  · exact .inl g
  exact .inr fun j b => (innerChain h s u l z r v t chain g hk j b).1

theorem extractActive (l : Link Eq x y) (i : Flow n x a) (j : Flow n y b)
    (r : Link (Spread d) b a) (ne : ¬ c.agrees x.raw y.raw a.raw b.raw) (hk : 0 < k) :
    ActiveWitness c k x.raw y.raw := by
  let m := n+k*(d+d)
  have aux (t : L) (w : Acc (Relation.TransGen (Skip m)) t) (f : Inside x.raw t.raw) :
      ∀ ⦃u a b⦄, Inside y.raw u.raw → Link Eq t u → Flow n t a → Flow n u b →
        Link (Spread d) b a → (¬ c.agrees t.raw u.raw a.raw b.raw) →
        ActiveWitness c k x.raw y.raw := by
    induction w with
    | intro t _ ih =>
      intro u a b g z p q e bad
      have s := Aim.live p.raw q.raw e.raw bad
      have sb := (z.raw.sol s).fwd q.raw
      obtain ⟨rs,v⟩ := runExists s
      obtain ⟨ps,o⟩ := runExists sb
      obtain ⟨_,h,both⟩ := e.run (spreadStable d) sb o
      apply Classical.byContradiction
      intro no
      suffices cut : NoCut n d ps.length t u a b
          (fun i => i ≤ rs.length ∧ AccessibleAt m t i) by
        obtain ⟨_,_,_,k'⟩ := activeAt z s p q e v o hk cut
        exact no ⟨_,_,_,_,_,_,_,f,g,z.raw,p.raw,q.raw,e.raw,bad,s,k'⟩
      intro i j le ⟨pos,src⟩ a' b' _
      have left := reached v pos
      have right := reached (z.equalRun s v) pos
      apply bad
      apply Aim.undo z.raw s left right e.raw sb
        (reached h (Nat.le_trans le (Nat.le_of_eq (ends both)))) (reached o le)
      apply childrenOf (m := m) (compare stableEq z s v pos).1 (s.fwd left.red)
        (left.inside f) (right.inside g) a' b' (compare (spreadStable d) e sb o le).1
      intro a b x' y' mv w t' k' l' p' q'
      apply Classical.byContradiction
      intro err
      apply no
      apply ih a _ w t' k' l' p' q' err
      rcases src with eq|path
      · rw [← eq] at mv
        exact .single (.direct mv)
      exact (Relation.TransGen.single (Skip.direct mv)).trans path
  exact aux _ (Acc.transGen (skipAccessible m x)) (.refl _) (.refl _) l i j r ne

end Events

end RangeH.Marks.Clock
