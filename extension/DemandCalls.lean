import extension.ForwardEdge

/- Select a single depth of required calls on two linked runs.
   The centre cannot be bypassed even with the extra freedom
   of the termination argument. -/
namespace RangeH.Marks.Clock
open L Frontier Events

def DemandSelection (k : Nat) (x y : Tm) (p : Nat → Nat) (s t : Nat → Tm) :=
  Sequence (k+k) x y p s t ∧ ActiveRun k x p s ∧ ProperRun (k+k) y p t ∧
    DemandRows k s t ∧ Hole.NoReturn (s k)

def DemandWitness (c : Aim) (k : Nat) (x y : Tm) :=
  ∃ u v a b p s t, Inside x u ∧ Inside y v ∧ Approx u v ∧
    Red u a ∧ Red v b ∧ Approx b a ∧ (¬ c.agrees u v a b) ∧ Sol u ∧
    DemandSelection k u v p s t

def ForwardWitness (c : Aim) (k : Nat) (x y : Tm) :=
  ∃ u v a b p s t, Inside x u ∧ Inside y v ∧ Approx u v ∧
    Red u a ∧ Red v b ∧ Approx b a ∧ (¬ c.agrees u v a b) ∧ Sol u ∧
    DemandSelection k u v p s t ∧ ForwardTest c k p s t

theorem ignore {f a b : Tm} (e : Red f (.lam (wk b))) : Sync (.ap f bot) (.ap f a) := by
  apply demandRight .hole (blank _) (.eq e.eqH)
  apply (Paired.beta (pairRefl (.refl _ (wk b))) (pairRefl (blank a))).sync.mpr
  rw [inst_wk,inst_wk]
  exact .refl _

namespace Events

variable {x y a b t : L} {k d n m : Nat} {rs ps : List Rank} {c : Aim} {C : Tm → Tm}

theorem Charge.active {r : Rank} (h : Charge m x) (p : Pop x r y) :
    Uses x.raw ∨ Hot m x := by
  obtain ⟨_,_,e,w⟩ := h
  cases e with
  | inner g l k _ => exact .inr ⟨_,_,_,_,_,rfl,g,l,k⟩
  | here =>
    obtain ⟨rs,_,_,u,m,_⟩ := exposeLambda p rfl
    obtain ⟨_,_,z,_,t⟩ := w
    cases z
    have a := reached u (Nat.le_refl _)
    rw [m] at a
    left
    refine ⟨_,_,_,_,rfl,a,?_⟩
    intro v e
    exact t (ignore (by rw [← e]; exact a.red))

theorem forwardAt (h : Link Eq x y) (s : Sol x.raw)
    (p : Flow n x a) (q : Flow n y b) (r : Link (Spread d) b a)
    (u : Run x rs) (v : Run b ps) (hk : 0 < k)
    (dC : Slot C) (sw : Shadow C x t) (bad : ¬ Focus c C x.raw y.raw a.raw b.raw)
    (stop : NoCut n d ps.length x y a b (LastAt (n+k*(d+d)) C x t rs.length)) :
    ∃ w g j, DemandSelection k x.raw y.raw w g j ∧
      (∀ U V, Inside U x.raw → Inside V y.raw →
        (∀ t', Descent (n+k*(d+d)) t' t → Children c (n+k*(d+d)) n d U V t') →
        ForwardTest c k w g j) := by
  have t := (h.raw.sol s).fwd q.raw
  obtain ⟨_,e,o⟩ := r.run (spreadStable d) t v
  obtain ⟨f,l⟩ := projection p u e
  obtain ⟨g,z⟩ := projection q (h.equalRun s u) v
  rw [← ends o] at l
  obtain ⟨i,lt,big,reach,ni,which⟩ := first h s u p q r.skew v stop (chooseDemand dC p q r.raw bad sw u _)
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
  obtain ⟨c',e'⟩ := seq.proper s ⟨k,by omega,ni⟩
  obtain ⟨_,pop⟩ := get u lt
  refine ⟨_,_,_,⟨seq,⟨c',?_⟩,e',demandRows h s u l z r v t chain which hk,
    fun _ a cut => cannotBypass dC p q r.raw bad u lt reach (cut.bypass a)⟩,
    fun _ _ left right ch => forwardEdge h s p q r u v e (ends o) l z chain seq dC bad
      reach left right ch⟩
  rcases which.active pop with g|g
  · exact .inl g
  exact .inr fun j b => (innerChain h s u l z r v t chain g hk j b).1

theorem demandAt (h : Link Eq x y) (s : Sol x.raw)
    (p : Flow n x a) (q : Flow n y b) (r : Link (Spread d) b a)
    (u : Run x rs) (v : Run b ps) (hk : 0 < k)
    (dC : Slot C) (sw : Shadow C x t) (bad : ¬ Focus c C x.raw y.raw a.raw b.raw)
    (stop : NoCut n d ps.length x y a b (LastAt (n+k*(d+d)) C x t rs.length)) :
    ∃ w g j, DemandSelection k x.raw y.raw w g j := by
  obtain ⟨_,_,_,w,_⟩ := forwardAt h s p q r u v hk dC sw bad stop
  exact ⟨_,_,_,w⟩

theorem extractForward (l : Link Eq x y) (i : Flow n x a) (j : Flow n y b)
    (r : Link (Spread d) b a) (ne : ¬ c.agrees x.raw y.raw a.raw b.raw) (hk : 0 < k) :
    ForwardWitness c k x.raw y.raw := by
  let m := n+k*(d+d)
  have aux (w : L) (acc : Acc (Relation.TransGen (Skip m)) w) :
      ∀ ⦃t u a b C⦄, Inside x.raw t.raw → Inside y.raw u.raw → Slot C → Shadow C t w →
        Link Eq t u → Flow n t a → Flow n u b → Link (Spread d) b a →
        (¬ Focus c C t.raw u.raw a.raw b.raw) → ForwardWitness c k x.raw y.raw := by
    induction acc with
    | intro w _ ih =>
      intro t u a b C f g slot shadow z p q e bad
      have fail := fun h => bad (Focus.lift slot z.raw e.raw h)
      have s := Aim.live (c := c) p.raw q.raw e.raw fail
      have sb := (z.raw.sol s).fwd q.raw
      obtain ⟨rs,v⟩ := runExists s
      obtain ⟨ps,o⟩ := runExists sb
      obtain ⟨_,h,both⟩ := e.run (spreadStable d) sb o
      apply Classical.byContradiction
      intro no
      have ch (w') (down : Descent m w' w) : Children c m n d x.raw y.raw w' := by
        intro _ _ _ _ _ _ s' mv w' i' j' l' p' q' e'
        exact Classical.byContradiction fun err =>
          no (ih _ (down.extend (.single mv)) i' j' s' w' l' p' q' e' err)
      suffices cut : NoCut n d ps.length t u a b (LastAt m C t w rs.length) by
        obtain ⟨_,_,_,k',w⟩ := forwardAt z s p q e v o hk slot shadow bad cut
        exact no ⟨_,_,_,_,_,_,_,f,g,z.raw,p.raw,q.raw,e.raw,fail,s,k',w _ _ f g ch⟩
      intro i j le last a' b' _
      obtain ⟨pos,_,down,atCut⟩ := last.1
      have left := reached v pos
      have right := reached (z.equalRun s v) pos
      apply bad
      apply Focus.undo slot z.raw s left right e.raw sb
        (reached h (Nat.le_trans le (Nat.le_of_eq (ends both)))) (reached o le)
      apply shadowChildren (m := m) slot (compare stableEq z s v pos).1
        (left.inside f) (right.inside g) a' b' (compare (spreadStable d) e sb o le).1 atCut
      intro _ _ _ _ _ _ s' mv w' i' j' l' p' q' e'
      exact ch _ down _ _ _ _ _ _ s' (.direct mv) w' i' j' l' p' q' e'
  exact aux _ (Acc.transGen (skipAccessible m x)) (.refl _) (.refl _) .hole
    (Shadow.refl _ _) l i j r (fun h => ne (Focus.whole.mp h))

theorem extractDemand (l : Link Eq x y) (i : Flow n x a) (j : Flow n y b)
    (r : Link (Spread d) b a) (ne : ¬ c.agrees x.raw y.raw a.raw b.raw) (hk : 0 < k) :
    DemandWitness c k x.raw y.raw := by
  obtain ⟨_,_,_,_,_,_,_,f,g,u,v,w,z,e,t,h,_⟩ := extractForward l i j r ne hk
  exact ⟨_,_,_,_,_,_,_,f,g,u,v,w,z,e,t,h⟩

end Events

end RangeH.Marks.Clock
