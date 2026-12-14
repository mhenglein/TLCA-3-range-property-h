import extension.VeiledRows
import extension.VeiledEdge

/- Descend at common events and at calls with independent
   operator and returning argument, carrying both substitutions. -/
namespace RangeH.Marks.Clock
open L Frontier Events

def PureWitness (c : Aim) (k : Nat) (x y : Tm) :=
  ∃ u v a b p s t l, Inside x u ∧ Inside y v ∧ (x = y → u = v) ∧ Approx u v ∧
    Red u a ∧ Red v b ∧ Approx b a ∧ (¬ c.agrees u v a b) ∧ Sol u ∧
    Interleaved k a b p s t ∧ SentSelection k l u v p s t ∧ PureTest c k l p s t

namespace Events

variable {x y a b t : L} {k d n m : Nat} {rs ps : List Rank} {c : Aim} {C : Tm → Tm}

def OpenNoCut (n count : Nat) (x y a b : L) (σ τ : MapL) (can : Nat → Prop) :=
  ∀ i j, j ≤ count → can i →
    Split n (state x i) (fill σ (state a j)) → Split n (state y i) (fill τ (state b j)) → False

theorem Nest.weaken {z} (p : Nest m k x z) (l : n ≤ m) : Nest n k x z := by
  induction p with
  | here => exact .here ..
  | inner a b h _ ih => exact .inner a b (Nat.le_trans l h) ih

theorem veiledAt {σ τ : MapL} (h : Link Eq x y) (s : Sol x.raw)
    (paths : Routes n x y (fill σ a) (fill τ b)) (r : Link (Spread d) b a)
    (vs : Veil σ) (vt : Veil τ) (ra : Rooted a.raw) (rb : Rooted b.raw)
    (u : Run x rs) (v : Run b ps) (hk : 0 < k)
    (dC : Slot C) (sw : Shadow C x t) (bad : ¬ Focus c C x.raw y.raw a.raw b.raw)
    (stop : OpenNoCut n ps.length x y a b σ τ (LastAt (n+k*(d+d)) C x t rs.length)) :
    ∃ w g j l, Interleaved k a.raw b.raw w g j ∧ SentSelection k l x.raw y.raw w g j ∧
      (∀ U V, Inside U x.raw → Inside V y.raw → (U = V → x.raw = y.raw) →
        (∀ t', Descent (n+k*(d+d)) t' t → OpenChildren c (n+k*(d+d)) n d U V t') →
        PureTest c k l w g j) := by
  have p := paths.red.1.trans vs.red
  have q := paths.red.2.trans vt.red
  have t := (h.raw.sol s).fwd q
  obtain ⟨_,e,o⟩ := r.run (spreadStable d) t v
  obtain ⟨f,g,u',v',cover,ending,ending'⟩ := paths.windows u (h.equalRun s u) (vs.run e ra) (vt.run v rb) (ends o)
  have l := u'.chart
  have z := v'.chart
  rcases chooseDemandRed dC p q r.raw bad sw u (n+k*(d+d)) with last|⟨i,lt,big,reach,ni,which⟩
  · rw [vs.state e ra (Nat.le_of_eq (ends o))] at ending
    rw [vt.state v rb (Nat.le_refl _)] at ending'
    exact (stop _ _ (Nat.le_refl _) last ending ending').elim
  have neq (j) (j' : j < ps.length) (ef : f j = i) (eg : g j = i) : False := by
    have a := l.split _ j'
    have b := z.split _ j'
    rw [ef,vs.state e ra (Nat.le_trans (Nat.le_of_lt j') (Nat.le_of_eq (ends o)))] at a
    rw [eg,vt.state v rb (Nat.le_of_lt j')] at b
    exact stop _ _ (Nat.le_of_lt j') reach a b
  obtain ⟨w,j,chain,early,rfl⟩ := veiledShift h s u u' v' cover r t v e (ends o)
    vs vt ra rb lt big neq
  have seq := veiledReadOff h s u l z r t v e (ends o) vs vt ra rb chain hk
  have le : j ≤ k := by rcases early.1 with a|a <;> omega
  obtain ⟨c',e'⟩ := seq.proper s ⟨j,le,ni⟩
  obtain ⟨_,pop⟩ := get u lt
  have c : Chain g f ps.length (j+(k-j)) w := by rwa [Nat.add_sub_of_le le]
  have low := Nat.add_le_add_left (Nat.mul_le_mul_right (d+d) (Nat.sub_le k j)) n
  have allInner := fun fire i hi =>
    veiledInnerChain (k := k) h s u l z r t v e (ends o) vs vt ra rb chain fire hk le i hi
      (by omega) (by omega)
  have deep : DeepCharge (n+k*(d+d)) (state x (w j)) →
      Deeper k j (fun i => (state x (w i)).raw) (fun i => (state y (w i)).raw) := by
    intro d
    refine ⟨allInner d.inner,?_⟩
    obtain ⟨_,_,a,b⟩ := d
    exact veiledDemandRows (lower := 1) h s u l z r t v e (ends o) vs vt ra rb c
      ⟨_,_,by omega,a.weaken low,b⟩ (by omega)
  refine ⟨_,_,_,_,veiledInterleave l z t v e (ends o) vs vt ra rb chain,⟨seq,early,c',e',?_,?_,
    fun _ a cut => cannotBypassRed dC p q r.raw bad u lt reach (cut.bypass a)⟩,
    fun _ _ left right eq ch => veiledEdge h s p q r u v e (ends o) vs vt ra rb
      l z chain seq dC bad
      reach left right eq deep ch⟩
  · rcases which.active pop with g|g
    · exact .inl g
    exact .inr (allInner g)
  obtain ⟨_,_,a,b⟩ := which
  obtain ⟨_,_,_,_,rows⟩ := veiledDemandRows (lower := 0) h s u l z r t v e (ends o) vs vt ra rb c
    ⟨_,_,Nat.zero_le _,a.weaken low,b⟩ (by omega)
  exact ⟨_,_,_,rows⟩

theorem extractPure (l : Link Eq x y) (i : Flow n x a) (j : Flow n y b)
    (r : Link (Spread d) b a) (ne : ¬ c.agrees x.raw y.raw a.raw b.raw) (hk : 0 < k) :
    PureWitness c k x.raw y.raw := by
  let m := n+k*(d+d)
  have aux (w : L) (acc : Acc (Relation.TransGen (Skip m)) w) :
      ∀ ⦃t u a b C σ τ⦄, Inside x.raw t.raw → Inside y.raw u.raw → (x.raw = y.raw → t.raw = u.raw) →
        Slot C → Shadow C t w →
        Link Eq t u → Veil σ → Veil τ → Routes n t u (fill σ a) (fill τ b) → Link (Spread d) b a →
        (¬ Focus c C t.raw u.raw a.raw b.raw) → PureWitness c k x.raw y.raw := by
    induction acc with
    | intro w _ ih =>
      intro t u a b C σ τ f g sync slot shadow z vs vt paths e bad
      have p := paths.red.1.trans vs.red
      have q := paths.red.2.trans vt.red
      have fail := fun h => bad (Focus.lift slot z.raw e.raw h)
      obtain ⟨s,sb,ra,rb⟩ := anchored (c := c) z.raw p.eqH q.eqH e.raw fail
      obtain ⟨rs,v⟩ := runExists s
      obtain ⟨ps,o⟩ := runExists sb
      obtain ⟨_,h,both⟩ := e.run (spreadStable d) sb o
      apply Classical.byContradiction
      intro no
      have ch (w') (down : Descent m w' w) : OpenChildren c m n d x.raw y.raw w' := by
        intro _ _ _ _ _ _ _ _ s' mv w' i' j' agree l' vs' vt' pq e'
        exact Classical.byContradiction fun err =>
          no (ih _ (down.extend mv) i' j' agree s' w' l' vs' vt' pq e' err)
      suffices cut : OpenNoCut n ps.length t u a b σ τ (LastAt m C t w rs.length) by
        obtain ⟨_,_,_,_,alt,k',w⟩ := veiledAt z s paths e vs vt ra rb v o hk slot shadow bad cut
        exact no ⟨_,_,_,_,_,_,_,_,f,g,sync,z.raw,p,q,e.raw,fail,s,alt,k',w _ _ f g sync ch⟩
      intro i j le last a' b'
      obtain ⟨pos,_,down,atCut⟩ := last.1
      have left := reached v pos
      have right := reached (z.equalRun s v) pos
      apply bad
      apply Focus.undo slot z.raw s left right e.raw sb
        (reached h (Nat.le_trans le (Nat.le_of_eq (ends both)))) (reached o le)
      have start : x.raw = y.raw → (state t i).raw = (state u i).raw := by
        intro h
        rw [sync h] at left
        exact left.sameEnd right
      exact veiledCommon slot (compare stableEq z s v pos).1
        (left.inside f) (right.inside g) start a' b' vs vt
        (compare (spreadStable d) e sb o le).1 atCut (ch _ down)
  exact aux _ (Acc.transGen (skipAccessible m x)) (.refl _) (.refl _) id .hole
    (Shadow.refl _ _) l .start .start (by rw [fillId,fillId]; exact routes i j) r (fun h => ne (Focus.whole.mp h))

end Events

end RangeH.Marks.Clock
