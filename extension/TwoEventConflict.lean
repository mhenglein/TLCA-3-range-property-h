import extension.TwoEventExits

/- Project actual steps on one pair of root tapes onto any
   finite set of observations of the operator words. The two
   conflicts occur in the same directed component. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index.Origin
open Frontier

variable {key : Word → Nat} {E F : Graph} {i j : Nat}
    {x y a b : L} {P Q ps qs : List Word}
    {c : Aim} {R S : Word → Word → Prop} {u v : Word}

theorem Reach.widen (p : Reach E i j) (h : ∀ ⦃i j⦄, E i j → F i j) : Reach F i j := by
  induction p with
  | nil => exact .nil _
  | cons e _ l => exact .cons (h e) l

theorem Exit.widen (p : Exit E i j) (h : ∀ ⦃i j⦄, E i j → F i j) : Exit F i j := by
  obtain ⟨_,_,r,e,t,k⟩ := p
  refine ⟨_,_,r.widen h,h e,t.widen h,?_⟩
  rcases k with v|⟨_,f,n,w⟩
  · exact .inl v
  exact .inr ⟨_,h f,n,w.widen h⟩

def image (key : Word → Nat) (R : Word → Word → Prop) : Graph :=
  fun i j => ∃ u v, R u v ∧ key u = i ∧ key v = j

def Conflict (key : Word → Nat) (E : Graph) (P Q : List Word) (u : Word) :=
  ∃ p ∈ P, ∃ q ∈ Q, Exit (flip E) (key u) (key p) ∧ Exit E (key u) (key q)

theorem Conflict.widen (w : Conflict key E P Q u) (h : ∀ ⦃i j⦄, E i j → F i j) :
    Conflict key F P Q u := by
  obtain ⟨_,e,_,f,i,j⟩ := w
  exact ⟨_,e,_,f,i.widen (fun _ _ a => h a),j.widen h⟩

/-- Take the same arbitrarily costly word with both conflicts.
    Even edges of the finite graph outside this pair of tapes
    can be discarded. -/
theorem conflict {vs : List Nat} (l : Match Eq x y) (p : Trip P x a) (q : Trip Q y b)
    (r : Approx b.raw a.raw) (v : Rich x) (w : Rich y)
    (bad : ¬ c.agrees x.raw y.raw a.raw b.raw)
    (key : Word → Nat)
    (nodes : ∀ ⦃i j⦄, Forced b a i j → key i ∈ vs ∧ key j ∈ vs) (n : Nat) :
    ∃ t z f g, Inside x.raw t.raw ∧ Inside y.raw z.raw ∧ Inside a.raw f.raw ∧ Inside b.raw g.raw ∧
      Match Eq t z ∧ Trip P t f ∧ Trip Q z g ∧ Match (Forced b a) g f ∧
      (¬ c.agrees t.raw z.raw f.raw g.raw) ∧ Sol t.raw ∧
      ∃ rs ps qs h, Tape t rs ∧ Tape z rs ∧ Tape g ps ∧ Tape f qs ∧
        Pairs (Forced b a) ps qs ∧ Delete Q rs ps ∧ Delete P rs qs ∧
        h ∈ rs ∧ Between (Edge ps qs) P Q h ∧ n ≤ Operand.fuel h ∧
        Conflict key (image key (Edge ps qs)) P Q h := by
  obtain ⟨m,i⟩ := finite a
  obtain ⟨k,j⟩ := finite b
  let K := m+k+1
  have pos : 1 ≤ K := by unfold K; omega
  have e := controlled (n := K) (forcedMatch r) (w.red q) (v.red p)
    (j.mono (by unfold K; omega)) (i.mono (by unfold K; omega))
  let ns := vs ++ P.map key ++ Q.map key
  let D := ceiling P + ceiling Q + 1
  obtain ⟨t,z,f,g,i,j,k,o,l,p,q,r,u,s,rs,ps,qs,h,d,b',a',c',e',m,w,mem,between,hi⟩ :=
    excursion (forcedClosed b a) l p q (forcedMatch r) bad (n+K^ns.length*D)
  refine ⟨_,_,_,_,i,j,k,o,l,p,q,r,u,s,_,_,_,_,d,b',a',c',e',m,w,mem,between,by omega,?_⟩
  have large := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hi) (Operand.size h)
  obtain ⟨⟨p,hp,u⟩,q,hq,t⟩ := between
  have sz {i j} (a : Edge ps qs i j) : Ratio K i j :=
    e'.edges.2 _ _ a _ (ratioClosed pos) e
  have inc {i j} (a : image key (Edge ps qs) i j) : i ∈ ns ∧ j ∈ ns := by
    obtain ⟨_,_,h,rfl,rfl⟩ := a
    obtain ⟨f,g⟩ := nodes (e'.edges.2 _ _ h)
    simp [ns,f,g]
  refine ⟨p,hp,q,hq,?_,?_⟩
  · exact exit (reverse u) (fun _ _ h => ⟨_,_,h,rfl,rfl⟩) (fun _ _ h => (sz h).2) pos
      (fun _ _ h => (inc h).2) (by simp [ns,List.mem_map.mpr ⟨_,hp,rfl⟩])
      (by have := bounds hp; unfold D; omega) large
  exact exit t (fun _ _ h => ⟨_,_,h,rfl,rfl⟩) (fun _ _ h => (sz h).1) pos
    (fun _ _ h => (inc h).1) (by simp [ns,List.mem_map.mpr ⟨_,hq,rfl⟩])
    (by have := bounds hq; unfold D; omega) large

theorem necessary {vs : List Nat} (l : Match Eq x y) (p : Trip P x a) (q : Trip Q y b)
    (r : Approx b.raw a.raw) (v : Rich x) (w : Rich y)
    (bad : ¬ c.agrees x.raw y.raw a.raw b.raw)
    (key : Word → Nat) (g : ∀ ⦃i j⦄, Forced b a i j → E (key i) (key j))
    (nodes : ∀ ⦃i j⦄, E i j → i ∈ vs ∧ j ∈ vs) (n : Nat) :
    ∃ h, n ≤ Operand.fuel h ∧ Conflict key E P Q h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,_,_,_,_,hi,d⟩ :=
    conflict l p q r v w bad key (fun _ _ x => nodes (g x)) n
  refine ⟨_,hi,d.widen ?_⟩
  rintro i j ⟨_,_,e,rfl,rfl⟩
  exact g (a.edges.2 _ _ e)

end RangeH.Marks.Clock.TwoEvent.History.Index.Origin
