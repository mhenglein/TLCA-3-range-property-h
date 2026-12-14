import extension.SentEdge

/- One chronological direction suffices. Demand runs from the
   earliest position to the end in comparison order. -/
namespace RangeH.Marks.Clock
open L Frontier Events

def SentSelection (k l : Nat) (x y : Tm) (p : Nat → Nat) (s t : Nat → Tm) :=
  Sequence k x y p s t ∧ Earliest k l p ∧ ProperRun k x p s ∧ ProperRun k y p t ∧
    (Uses (s l) ∨ ∀ i, i ≤ k → Inner (s i) ∧ Inner (t i)) ∧
    RowsFrom l (k-l) s t ∧ Hole.NoReturn (s l)

def SentWitness (c : Aim) (k : Nat) (x y : Tm) :=
  ∃ u v a b p s t l, Inside x u ∧ Inside y v ∧ (x = y → u = v) ∧ Approx u v ∧
    Red u a ∧ Red v b ∧ Approx b a ∧ (¬ c.agrees u v a b) ∧ Sol u ∧
    SentSelection k l u v p s t ∧ SendTest c k l p s t

namespace Events

variable {x y a b t : L} {k d n m : Nat} {rs ps : List Rank} {c : Aim} {C : Tm → Tm}

theorem Charge.weaken (h : Charge m x) (le : n ≤ m) : Charge n x := by
  obtain ⟨i,z,u,r⟩ := h
  refine ⟨i,z,?_,r⟩
  clear r
  induction u with
  | here => exact .here ..
  | inner a l b _ ih => exact .inner a l (Nat.le_trans le b) ih

theorem sentAt (h : Link Eq x y) (s : Sol x.raw)
    (paths : Routes n x y a b) (r : Link (Spread d) b a)
    (u : Run x rs) (v : Run b ps) (hk : 0 < k)
    (dC : Slot C) (sw : Shadow C x t) (bad : ¬ Focus c C x.raw y.raw a.raw b.raw)
    (stop : NoCut n d ps.length x y a b (LastAt (n+k*(d+d)) C x t rs.length)) :
    ∃ w g j l, SentSelection k l x.raw y.raw w g j ∧
      (∀ U V, Inside U x.raw → Inside V y.raw → (U = V → x.raw = y.raw) →
        (∀ t', Descent (n+k*(d+d)) t' t → RouteChildren c (n+k*(d+d)) n d U V t') →
        SendTest c k l w g j) := by
  obtain ⟨p,q⟩ := paths.red
  have t := (h.raw.sol s).fwd q
  obtain ⟨_,e,o⟩ := r.run (spreadStable d) t v
  obtain ⟨f,g,u',v',cover,ending,ending'⟩ := paths.windows u (h.equalRun s u) e v (ends o)
  have l := u'.chart
  have z := v'.chart
  rcases chooseDemandRed dC p q r.raw bad sw u (n+k*(d+d)) with last|⟨i,lt,big,reach,ni,which⟩
  · exact (stop _ _ (Nat.le_refl _) last ending ending'
      (compare (spreadStable d) r t v (Nat.le_refl _)).1.skew).elim
  have along (j) (l : j < ps.length) := compare (spreadStable d) r t v (Nat.le_of_lt l)
  have neq (j) (j' : j < ps.length) (ef : f j = i) (eg : g j = i) : False := by
    have a := l.split _ j'
    have b := z.split _ j'
    rw [ef] at a
    rw [eg] at b
    exact stop _ _ (Nat.le_of_lt j') reach a b (along _ j').1.skew
  obtain ⟨w,j,chain,early,rfl⟩ := laterShift h s u u' v' cover (fun j j' => (along _ j').2 j') lt big neq
  have seq : Sequence k x.raw y.raw w (fun j => (state x (w j)).raw)
      (fun j => (state y (w j)).raw) := by
    have eq : k = k-1+1 := by omega
    rw [eq] at chain ⊢
    exact Chart.readOff h s u l z r.skew t v chain
  have le : j ≤ k := by rcases early.1 with a|a <;> omega
  obtain ⟨c',e'⟩ := seq.proper s ⟨j,le,ni⟩
  obtain ⟨_,pop⟩ := get u lt
  refine ⟨_,_,_,_,⟨seq,early,c',e',?_,?_,
    fun _ a cut => cannotBypassRed dC p q r.raw bad u lt reach (cut.bypass a)⟩,
    fun _ _ left right eq ch => sendEdge h s p q r u v e (ends o) l z chain seq dC bad
      reach left right eq ch⟩
  · rcases which.active pop with g|g
    · exact .inl g
    exact .inr (Chart.innerChain h s u l z r v t chain g hk le · · (by omega) (by omega))
  have c : Chain g f ps.length (j+(k-j)) w := by rwa [Nat.add_sub_of_le le]
  exact Chart.demandRows h s u l z r v t c
    (which.weaken (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le k j)) _)) (by omega)

theorem Descent.flex (w : Descent m t x) (h : Relation.TransGen (Flex m) y t) :
    Relation.TransGen (Flex m) y x := by
  rcases w with rfl|w
  · exact h
  apply h.trans
  clear h
  induction w with
  | single e => exact .single e.flex
  | tail _ e i => exact .tail i e.flex

theorem extractSent (l : Link Eq x y) (i : Flow n x a) (j : Flow n y b)
    (r : Link (Spread d) b a) (ne : ¬ c.agrees x.raw y.raw a.raw b.raw) (hk : 0 < k) :
    SentWitness c k x.raw y.raw := by
  let m := n+k*(d+d)
  have aux (w : L) (acc : Acc (Relation.TransGen (Flex m)) w) :
      ∀ ⦃t u a b C⦄, Inside x.raw t.raw → Inside y.raw u.raw → (x.raw = y.raw → t.raw = u.raw) →
        Slot C → Shadow C t w →
        Link Eq t u → Routes n t u a b → Link (Spread d) b a →
        (¬ Focus c C t.raw u.raw a.raw b.raw) → SentWitness c k x.raw y.raw := by
    induction acc with
    | intro w _ ih =>
      intro t u a b C f g sync slot shadow z paths e bad
      obtain ⟨p,q⟩ := paths.red
      have fail := fun h => bad (Focus.lift slot z.raw e.raw h)
      have s := Aim.live (c := c) p q e.raw fail
      have sb := (z.raw.sol s).fwd q
      obtain ⟨rs,v⟩ := runExists s
      obtain ⟨ps,o⟩ := runExists sb
      obtain ⟨_,h,both⟩ := e.run (spreadStable d) sb o
      apply Classical.byContradiction
      intro no
      have ch (w') (down : Descent m w' w) : RouteChildren c m n d x.raw y.raw w' := by
        intro _ _ _ _ _ _ s' mv w' i' j' agree l' pq e'
        exact Classical.byContradiction fun err =>
          no (ih _ (down.flex mv) i' j' agree s' w' l' pq e' err)
      suffices cut : NoCut n d ps.length t u a b (LastAt m C t w rs.length) by
        obtain ⟨_,_,_,_,k',w⟩ := sentAt z s paths e v o hk slot shadow bad cut
        exact no ⟨_,_,_,_,_,_,_,_,f,g,sync,z.raw,p,q,e.raw,fail,s,k',w _ _ f g sync ch⟩
      intro i j le last a' b' _
      obtain ⟨pos,_,down,atCut⟩ := last.1
      have left := reached v pos
      have right := reached (z.equalRun s v) pos
      apply bad
      apply Focus.undo slot z.raw s left right e.raw sb
        (reached h (Nat.le_trans le (Nat.le_of_eq (ends both)))) (reached o le)
      apply shadowChildrenSame (m := m) slot (compare stableEq z s v pos).1
        (left.inside f) (right.inside g) a' b' (compare (spreadStable d) e sb o le).1 atCut
      intro _ _ _ _ _ _ s' mv w' i' j' agree l' p' q' e'
      have start : x.raw = y.raw → (state t i).raw = (state u i).raw := by
        intro h
        rw [sync h] at left
        exact left.sameEnd right
      exact ch _ down _ _ _ _ _ _ s' (.single (Skip.flex (.direct mv))) w' i' j'
        (fun e => agree (start e)) l' (routes p' q') e'
  exact aux _ (Acc.transGen (flexAccessible m x)) (.refl _) (.refl _) id .hole
    (Shadow.refl _ _) l (routes i j) r (fun h => ne (Focus.whole.mp h))

end Events

end RangeH.Marks.Clock
