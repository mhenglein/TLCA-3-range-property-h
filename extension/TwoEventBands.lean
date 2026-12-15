import extension.TwoEventChoice

/- Track two changes of opposite signs, in the same rows and on
   the same fixed lists. The inner endpoints may change at each step. -/
namespace RangeH.Marks.Clock.TwoEvent.Track
open Tm Frontier Words Sites

structure Stage where
  low : Tm
  mid : Tm
  top : Tm
  out : Band
  back : Band

structure Witness (c : Colour) (g h : Rule) (n m : Nat) (s : Stage) : Prop where
  left : Refines c s.low s.mid s.out
  right : Refines c.other s.mid s.top s.back
  sharp : Sharp c s.out.low s.out.high
  also : Sharp c.other s.back.low s.back.high
  span : ∃ w, Frame g h n m s.low s.mid s.top w w

structure StepTo (g h : Rule) (n m : Nat) (s v : Stage) : Prop where
  lower : Layers g n s.low v.low
  middle : Layers g n s.mid v.mid
  upper : Layers g n s.top v.top
  diagonal : Layers h m s.low v.top
  left : Through g n s.out v.out
  right : Through g n s.back v.back

variable {c : Colour} {g h : Rule} {n m : Nat} {s v : Stage}

theorem Witness.next (a : Witness c g h n m s) (k : g.Down) :
    ∃ v, Witness c g h n m v ∧ StepTo g h n m s v := by
  obtain ⟨r,b⟩ := a.span
  obtain ⟨e,u,pe,j,f,sb⟩ := a.right.step b.upper k
  obtain ⟨d,t,pd,i,w,sa⟩ := a.left.step pe k
  obtain ⟨z,q,p⟩ := pd.cross b.lower
  have ne : ¬ H d e := fun l => b.strict (pd.path.red.eqH.trans (l.trans pe.path.red.eqH.symm))
  exact ⟨⟨d,e,r,t,u⟩,⟨i,j,sa,sb,z,i.shape,j.shape,ne,p,q,.refl _ _⟩,
    pd,pe,b.upper,b.lower,w,f⟩

theorem Witness.distinct (a : Witness c g h n m s) : s.out.pos ≠ s.back.pos := by
  intro e
  have h := a.left.2.1.live.mono (approxTrans a.left.2.2 a.right.1)
  exact a.right.2.1.cut.missing (e ▸ h)

def BandRun (c : Colour) (g h : Rule) (n m : Nat) (u : Nat → Stage) :=
  ∀ i : Nat, Witness c g h n m (u i) ∧ StepTo g h n m (u i) (u (i+1))

theorem Witness.forever (w : Witness c g h n m s) (k : g.Down) :
    ∃ u : Nat → Stage, u 0 = s ∧ BandRun c g h n m u := by
  let P := Witness c g h n m
  have more (r : {r // P r}) : ∃ t : {t // P t}, StepTo g h n m r.val t.val := by
    obtain ⟨v,a,b⟩ := next r.property k
    exact ⟨⟨_,a⟩,b⟩
  let seq : Nat → {r // P r} := Nat.rec ⟨s,w⟩ (fun _ r => Classical.choose (more r))
  exact ⟨fun i => (seq i).val,rfl,fun i =>
    ⟨(seq i).property,Classical.choose_spec (more (seq i))⟩⟩

variable {u : Nat → Stage} {f l r : Tm} {ps qs : List Contraction}

theorem BandRun.away (a : BandRun c g h n m u) :
    ∀ d, ∃ t, ∀ i, t ≤ i → d ≤ depth (u i).out.pos ∧ d ≤ depth (u i).back.pos := by
  have e : Diagram (fun i => (u i).low) (fun i => (u i).top) :=
    diagram (fun i => approxTrans (a i).1.left.shape (a i).1.right.shape)
      (fun i => (a i).2.lower.path.red) (fun i => (a i).2.diagonal.path.red)
  intro d
  obtain ⟨t,r⟩ := e.stabilizes d
  refine ⟨t,?_⟩
  intro i l
  have aux {b s} (p : Refines b (u i).low (u i).top s) : d ≤ depth s.pos :=
    Nat.le_of_not_gt fun k => p.2.1.cut.missing
      ((r i l _ k (p.2.1.live.mono p.2.2)).mono p.1)
  have w := (a i).1
  exact ⟨aux (w.left.enlarge (.refl _ _) w.right.shape),
    aux (w.right.enlarge w.left.shape (.refl _ _))⟩

theorem BandRun.late (a : BandRun c g h n m u) (b : Nat) (pick : Bool) :
    let side (x : Stage) := if pick then x.out else x.back
    ∃ i, b ≤ i ∧ depth (side (u i)).pos < depth (side (u (i+1))).pos ∧
      ∃ t v, raw t = (side (u i)).high ∧ Approx (side (u (i+1))).high (raw v) ∧
        At t (side (u i)).pos [[]] ∧ Holds [] v (side (u (i+1))).pos ∧ Event g [] n t v := by
  intro side
  suffices ∃ i, b ≤ i ∧ depth (side (u i)).pos < depth (side (u (i+1))).pos by
    obtain ⟨i,l,r⟩ := this
    refine ⟨i,l,r,?_⟩
    unfold side at r ⊢
    cases pick
    · exact (a i).2.right.event (a (i+1)).1.right r
    exact (a i).2.left.event (a (i+1)).1.left r
  apply Classical.byContradiction
  intro z
  have aux (i) (l : b ≤ i) : depth (side (u i)).pos ≤ depth (side (u b)).pos := by
    induction l with
    | refl => exact Nat.le_refl _
    | step h j => exact Nat.le_trans (Nat.le_of_not_gt fun p => z ⟨_,h,p⟩) j
  obtain ⟨t,k⟩ := a.away (depth (side (u b)).pos+1)
  have v := k (t+b) (by omega)
  have j := aux (t+b) (by omega)
  unfold side at v j
  cases pick <;> simp at v j <;> omega

def initial (f : Tm) := Band.mk (ap f (lam bot)) (ap f ident) [true,false] 0

theorem switches (cl : Closed f) (p : Serial (ap f ident) ps l)
    (q : Serial (ap f (Tm.v 0)) qs r) (a : Approx l r)
    (lo : c.on (ap f bot)) (hi : ¬ c.on (ap f ident)) :
    ∃ u : Nat → Stage, (u 0).mid = l ∧ (u 0).top = inst r (lam bot) ∧
      Through (fromList true ps) ps.length (initial f) (u 0).out ∧
      BandRun c (fromList true ps) (generated qs) ps.length qs.length u ∧
      ∀ i, H (u i).low (ap f bot) ∧ H (u i).mid (ap f ident) ∧ H (u i).top (ap f bot) := by
  let t := lam bot
  have e : Cut [true,false] 0 (ap f ident) (ap f t) := .right f (.under (.here _))
  have v : H (ap f t) (ap f bot) := .app (.refl _) absBot
  have b : Focus c (ap f t) (ap f ident) [true,false] 0 := ⟨e,(c.congr v).mpr lo,hi⟩
  have j : Approx l (inst r t) := by
    have a' := a.mapSub (s := push t Tm.v) (r := push t Tm.v) (fun _ => .refl _ _)
    have z : Closed l := p.red.bdd ⟨cl,ci⟩
    rwa [z.fixed] at a'
  have h : Layers (generated qs) qs.length (ap f (Tm.v 0)) r :=
    within q (fun _ i => ⟨_,i,.original _⟩)
  have k := h.supply t
  unfold inst at k
  rw [sub,cl.fixed] at k
  have st : Refines c (ap f t) (ap f ident) (initial f) := ⟨.refl _ _,b,.refl _ _⟩
  obtain ⟨x,out,px,ft,tr,sa⟩ := st.step (assigned true p) (copied true ps)
  have el : ¬ c.on l := fun y => hi ((c.congr p.red.eqH).mpr y)
  have er : c.on (inst r t) := (c.congr k.path.red.eqH).mp b.first
  obtain ⟨back,rt,sb⟩ := findFocus (c := c.other) j el (fun w => w er)
  obtain ⟨z,h₁,h₂⟩ := px.cross k
  have ne : ¬ H x l := fun s => b.strict (px.path.red.eqH.trans (s.trans p.red.eqH.symm))
  have w : Witness c (fromList true ps) (generated qs) ps.length qs.length
      ⟨x,l,inst r t,out,back⟩ := ⟨ft,rt,sa,sb,z,ft.shape,j,ne,h₂,h₁,.refl _ _⟩
  obtain ⟨u,eq,d⟩ := w.forever (copied true ps)
  refine ⟨u,by rw [eq],by rw [eq],by rw [eq]; exact tr,d,?_⟩
  intro i
  induction i with
  | zero =>
    rw [eq]
    exact ⟨px.path.red.eqH.symm.trans v,p.red.eqH.symm,k.path.red.eqH.symm.trans v⟩
  | succ i j =>
    have s := (d i).2
    exact ⟨s.lower.path.red.eqH.symm.trans j.1,s.middle.path.red.eqH.symm.trans j.2.1,
      s.diagonal.path.red.eqH.symm.trans j.1⟩

end RangeH.Marks.Clock.TwoEvent.Track
