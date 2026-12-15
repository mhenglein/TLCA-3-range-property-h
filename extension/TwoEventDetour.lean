import extension.TwoEventWalk
import extension.TwoEventSpines

/- The first sufficiently expensive root event has to be displaced
   on the actual two projections. So does every earlier retained
   event, including those with a repeated operator history. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index
open Frontier

variable {x y a b : L} {P Q rs ps qs : List Word} {R : Word → Word → Prop}
  {m i j : Nat} {c : Aim} {f g : Nat → Nat}

def Displaced (m : Nat) (rs : List Word) (n : Nat) (f g : Nat → Nat) (i : Nat) :=
  i < rs.length ∧ m ≤ Operand.fuel (item rs i) ∧ Before rs i m ∧
    ∀ j, j ≤ i → ¬ Fixed n f g j

def Test (P Q : List Word) (R : Word → Word → Prop) (m : Nat) (x y a b : L) :=
  ∃ rs ps qs f g i, Tape x rs ∧ Tape y rs ∧ Tape b ps ∧ Tape a qs ∧
    Pairs R ps qs ∧ Record Q y b rs ps f ∧ Record P x a rs qs g ∧
    Displaced m rs ps.length f g i

theorem lengths (j : Pairs R ps qs) : ps.length = qs.length := by
  induction j <;> simp_all

private theorem initial (rs : List Word) (m : Nat) :
    Before rs rs.length m ∨
      ∃ i, i < rs.length ∧ m ≤ Operand.fuel (item rs i) ∧ Before rs i m := by
  by_cases w : Before rs rs.length m
  · exact .inl w
  have h : ∃ i, i < rs.length ∧ m ≤ Operand.fuel (item rs i) := by
    apply Classical.byContradiction
    exact fun t => w (fun i l => Nat.lt_of_not_ge fun k => t ⟨_,l,k⟩)
  obtain ⟨i,v⟩ := h
  obtain ⟨i,u,s⟩ := TwoEvent.Minimum.chooseNat id
    (fun j => j < rs.length ∧ m ≤ Operand.fuel (item rs j)) v
  exact .inr ⟨_,u.1,u.2,fun j l => Nat.lt_of_not_ge fun k =>
    (Nat.not_lt_of_ge (s j ⟨Nat.lt_trans l u.1,k⟩)) l⟩

private theorem split (w : ClosedUnder R) (l : Match Eq x y) (s : Sol x.raw)
    (p : Trip P x a) (q : Trip Q y b) (r : Match R b a) (m : Nat) :
    Test P Q R m x y a b ∨
    ∃ u v t z i j, Start m i x u ∧ Start m i y v ∧ Start m j a t ∧ Start m j b z ∧
      Divide P u t ∧ Divide Q v z ∧ Match Eq u v ∧ Match R z t := by
  have sb := (l.raw.sol s).fwd q.raw
  obtain ⟨rs,d⟩ := tapeExists s
  obtain ⟨_,e,u⟩ := d.matching s closedEq l
  cases u.same
  obtain ⟨ps,h⟩ := tapeExists sb
  obtain ⟨qs,k,j⟩ := h.matching sb w r
  obtain ⟨f,v⟩ := trace e h q (l.raw.sol s)
  obtain ⟨g,t⟩ := trace d k p s
  suffices Test P Q R m x y a b ∨ ∃ i o, AtCut P x a i o m ∧ AtCut Q y b i o m by
    rcases this with a|⟨_,_,⟨_,_,a,b,c⟩,_,_,d,e,f⟩
    · exact .inl a
    exact .inr ⟨_,_,_,_,_,_,a,d,b,e,c,f,Start.matched closedEq l s a d,
      Start.matched w r sb e b⟩
  rcases initial rs m with cap | ⟨i,o,hi,low⟩
  · have q := t.last m cap
    rw [← lengths j] at q
    exact .inr ⟨_,_,q,v.last m cap⟩
  by_cases aa : ∃ z, z ≤ i ∧ Fixed ps.length f g z
  · obtain ⟨z,zi,u,ul,rfl,y⟩ := aa
    have cap : Before rs (f u) m := fun a l => low _ (Nat.lt_of_lt_of_le l zi)
    have b := t.cut (m := m) (i := u) (by rwa [← lengths j]) (by rwa [y])
    rw [y] at b
    exact .inr ⟨_,_,b,v.cut ul cap⟩
  exact .inl ⟨_,_,_,_,_,_,d,e,h,k,j,v,t,o,hi,low,fun _ z y => aa ⟨_,z,y⟩⟩

theorem displaced (w : ClosedUnder R) (l : Match Eq x y) (p : Trip P x a)
    (q : Trip Q y b) (r : Match R b a) (bad : ¬ c.agrees x.raw y.raw a.raw b.raw) (m) :
    Find c R P Q (Test P Q R m) m x x.raw y.raw a.raw b.raw :=
  descent _ m (fun _ _ _ _ l s p q r => split w l s p q r m) l p q r bad

def Traversal (P Q : List Word) (R : Word → Word → Prop) (m : Nat) (x y a b : L) :=
  ∃ rs ps qs f g i, Tape x rs ∧ Tape y rs ∧ Tape b ps ∧ Tape a qs ∧
    Pairs R ps qs ∧ Record Q y b rs ps f ∧ Record P x a rs qs g ∧
    Displaced m rs ps.length f g i ∧
    ∃ up u w, u < rs.length ∧ w < rs.length ∧
      (∀ j, j < qs.length → g j ≠ u) ∧ (∀ j, j < ps.length → f j ≠ w) ∧
      item rs u ∈ P ∧ item rs w ∈ Q ∧ Order up u i ∧ Order up i w ∧
      Walk up ps.length f g u i ∧ Walk up ps.length f g i w

theorem ordered (w : ClosedUnder R) (l : Match Eq x y) (p : Trip P x a)
    (q : Trip Q y b) (r : Match R b a) (bad : ¬ c.agrees x.raw y.raw a.raw b.raw)
    (m : Nat) (o : ∀ v ∈ P, Operand.fuel v < m) (t : ∀ v ∈ Q, Operand.fuel v < m) :
    Find c R P Q (Traversal P Q R m) m x x.raw y.raw a.raw b.raw := by
  obtain ⟨_,_,_,_,i,j,k,v,u,z,h,e,d,s,visit,_,_,_,_,_,_,x,y,b,a,p',f,g,w⟩ :=
    displaced w l p q r bad m
  exact ⟨_,_,_,_,i,j,k,v,u,z,h,e,d,s,visit,_,_,_,_,_,_,x,y,b,a,p',f,g,w,
    route f g (lengths p') w.1 (fun r => Nat.not_lt_of_ge w.2.1 (t _ r))
      (fun r => Nat.not_lt_of_ge w.2.1 (o _ r)) (w.2.2.2 _ (Nat.le_refl _))⟩

end RangeH.Marks.Clock.TwoEvent.History.Index
