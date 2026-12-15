import extension.TwoEventRelay

/- Infinite transfer from the designated transposed example, even
   when the supplied identity fires in the lower reduction. -/
namespace RangeH.Marks.Clock.TwoEvent.Track
open Tm Frontier Sites

variable {x y z l r f : Tm} {g h : Rule} {ps qs : List Contraction} {n m : Nat}

theorem within (l : Serial x ps y) (e : ∀ p ∈ ps, g.use p.body p.arg) :
    Layers g ps.length x y := by
  induction l with
  | nil => exact .nil _
  | cons p _ i =>
    have k : g.use p.body p.arg := e p List.mem_cons_self
    exact .next (p.ctx.dev (.beta k (.refl _ _) (.refl _ _)))
      (i fun q h => e _ (List.mem_cons_of_mem _ h))

theorem assigned (d) (l : Serial x ps y) :
    Layers (fromList d ps) ps.length x y := by
  refine within l (fun p t => ⟨p,t,id,_,_,InstanceOf.original p,?_⟩)
  cases d <;> exact ⟨Shape.refl _ _,Shape.refl _ _⟩

theorem Layers.supply (l : Layers g n x y) (t) : Layers g n (inst x t) (inst y t) := by
  induction l with
  | nil => exact .nil _
  | next f _ i => exact .next (f.mapSub (fun _ => .refl _ _)) i

structure Row where
  base : Tm
  mid : Tm
  top : Tm
  path : Words.Addr
  index : Nat

def Ready (g h n m) (s : Row) := Point g h n m s.base s.mid s.top s.path s.index

def Follows (g h n m) (s t : Row) :=
  Link g n s.base s.mid s.top s.path t.base t.mid t.top t.path ∧ Layers h m s.base t.top

theorem forever (c : g.Down) {a : Row} (start : Ready g h n m a) :
    ∃ s : Nat → Row, s 0 = a ∧
      ∀ i, Ready g h n m (s i) ∧ Follows g h n m (s i) (s (i+1)) := by
  let P := Ready g h n m
  have more (r : {r // P r}) : ∃ t : {t // P t}, Follows g h n m r.val t.val := by
    obtain ⟨x,z,y,p,i,b,e⟩ := Point.next r.property c
    exact ⟨⟨⟨x,z,y,p,i⟩,b⟩,e⟩
  let seq : Nat → {r // P r} := Nat.rec ⟨a,start⟩ (fun _ r => Classical.choose (more r))
  exact ⟨fun i => (seq i).val,rfl,fun i =>
    ⟨(seq i).property,Classical.choose_spec (more (seq i))⟩⟩

def first (f r : Tm) (s : Row) :=
  s.top = inst r (lam bot) ∧ H s.base (ap f bot) ∧
  LinkSource f s.mid s.path
where
  LinkSource (f z : Tm) (p : Words.Addr) :=
    ∃ t u w, Words.raw t = ap f ident ∧ Words.raw u = z ∧
      Words.At t [true,false] [[]] ∧
      (∀ j w, Words.At t j w → [] ∈ w → j = [true,false]) ∧
      Words.Trace t u ∧ Words.At u p w ∧ [] ∈ w

theorem stream (c : Closed f) (p : Layers g n (ap f ident) l)
    (q : Layers h m (ap f (v 0)) r) (k : g.Down)
    (a : Approx l r) (bad : ¬ H (ap f ident) (ap f bot)) :
    ∃ s : Nat → Row, first f r (s 0) ∧ (s 0).mid = l ∧
      ∀ i, Ready g h n m (s i) ∧ Follows g h n m (s i) (s (i+1)) := by
  let t := lam bot
  have e : Cut [true,false] 0 (ap f ident) (ap f t) := .right f (.under (.here _))
  have u : H (ap f t) (ap f bot) := .app (.refl _) absBot
  have b : ¬ H (ap f t) (ap f ident) := fun eq => bad (eq.symm.trans u)
  have cl : Closed l := p.path.red.bdd ⟨c,ci⟩
  have j : Approx l (inst r t) := by
    have h := a.mapSub (s := push t v) (r := push t v) (fun _ => .refl _ _)
    rwa [cl.fixed] at h
  have v := q.supply t
  unfold inst at v
  rw [sub,c.fixed] at v
  have d : Frame g h n m (ap f t) (ap f ident) (ap f ident) l (inst r t) :=
    ⟨e.prunes,.refl _ _,b,p,v,j⟩
  obtain ⟨y,f',w,h',o⟩ := e.mark
  have mark : Mark (ap f t) (ap f ident) y [] :=
    ⟨f',by rw [w]; exact .refl _ _,by rw [w]; exact fun s => b s.eqH⟩
  obtain ⟨x,_,_,p',i,_,_,_,pd,_,next,el,tr,eq,atb,letter,cut,db,ne,co,bo,no⟩ :=
    via d k mark p (.refl _ _)
  have s : Ready g h n m ⟨x,l,inst r t,p',i⟩ := ⟨⟨_,next⟩,_,_,cut,db,ne,co,bo,no⟩
  obtain ⟨r,e',g'⟩ := forever k s
  refine ⟨_,?_,?_,g'⟩
  · rw [e']
    exact ⟨rfl,pd.path.red.eqH.symm.trans u,_,_,_,f',eq,h',o,tr.trace,atb,letter⟩
  rw [e']

/-- A single chain for the actual pair of contraction lists. The first
    permits pruned instances and the second only literal instances. -/
theorem original (c : Closed f) (p : Serial (ap f ident) ps l)
    (q : Serial (ap f (v 0)) qs r) (a : Approx l r)
    (bad : ¬ H (ap f ident) (ap f bot)) :
    ∃ s : Nat → Row, first f r (s 0) ∧ (s 0).mid = l ∧
      ∀ i, Ready (fromList true ps) (generated qs) ps.length qs.length (s i) ∧
        Follows (fromList true ps) (generated qs) ps.length qs.length (s i) (s (i+1)) ∧
        H (s i).base (ap f bot) ∧ H (s i).mid (ap f ident) ∧ H (s i).top (ap f bot) := by
  have h : Layers (generated qs) qs.length (ap f (v 0)) r :=
    within q (fun _ i => ⟨_,i,.original _⟩)
  obtain ⟨s,b,j,d⟩ := stream c (assigned true p) h (copied true ps) a bad
  have w (i) : H (s i).base (ap f bot) ∧ H (s i).mid (ap f ident) := by
    induction i with
    | zero => exact ⟨b.2.1,j.symm ▸ p.red.eqH.symm⟩
    | succ i k =>
      have v := (d i).2.1
      exact ⟨v.1.path.red.eqH.symm.trans k.1,v.2.1.path.red.eqH.symm.trans k.2⟩
  refine ⟨s,b,j,fun i => ⟨(d i).1,(d i).2,(w i).1,(w i).2,?_⟩⟩
  exact (Point.interval (d i).1).2.2.2.1.symm.trans (w i).1

end RangeH.Marks.Clock.TwoEvent.Track
