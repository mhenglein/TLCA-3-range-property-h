import extension.TwoEventSites

/- Read all permitted firings from the original finite list.
   Keep both the direction of copying and the actual middle. -/
namespace RangeH.Marks.Clock.TwoEvent.Sites
open Tm Frontier Minimum

variable {x y z u t m a b r : Tm} {d : Bool} {h : Rule}
  {ps qs : List Contraction}

private theorem Edge.follow (p : Edge d x y) (e : Red y t) :
    ∃ z, Red x z ∧ Edge d z t := by
  cases d with
  | true => exact followLeft p e
  | false => exact followRight p e

private theorem Edge.applied (p : Edge d x y) (s) : Edge d (sub s x) (sub s y) := by
  cases d with
  | true => exact (show Approx y x from p).mapSub (fun _ => .refl _ _)
  | false => exact (show Approx x y from p).mapSub (fun _ => .refl _ _)

/-- First substitute outside the redex and reduce internally.
    Prune for the upper path and enlarge for the lower path.
    Only a live original can supply a live copy. -/
def Fits (d : Bool) (c : Contraction) (b a : Tm) :=
  (Sol (ap (lam b) a) → Sol (ap (lam c.body) c.arg)) ∧
  ∃ f t, InstanceOf c f t ∧ Edge d f b ∧ Edge d t a

def fromList (d : Bool) (ps : List Contraction) : Rule where
  use b a := ∃ c ∈ ps, Fits d c b a
  step := by
    rintro _ _ _ _ ⟨c,e,k,_,_,v,i,j⟩ l r
    obtain ⟨_,p,w⟩ := i.follow l.red
    obtain ⟨_,q,f⟩ := j.follow r.red
    obtain ⟨s,a,b⟩ := v
    exact ⟨_,e,fun z => k (z.back (l.red.lam.ap r.red)),_,_,⟨s,a.trans p,b.trans q⟩,w,f⟩
  subst := by
    rintro b a ⟨c,e,k,_,_,v,i,j⟩ s
    exact ⟨_,e,fun z => k (Sol.pull (t := ap (lam b) a) (s := s) z),
      _,_,v.subst s,i.applied _,j.applied _⟩

theorem copied (d ps) : Copies d (fromList d ps) := by
  cases d with
  | true =>
    rintro _ _ _ _ l r s ⟨c,e,k,_,_,v,i,j⟩
    exact ⟨c,e,fun _ => k ((Shape.app (.abs l) r).sol s),
      _,_,v,approxTrans l i,approxTrans r j⟩
  | false =>
    rintro _ _ _ _ l r s ⟨c,e,k,_,_,v,i,j⟩
    exact ⟨c,e,fun _ => k s,_,_,v,approxTrans i l,approxTrans j r⟩

theorem given (d) (p : Serial x ps y) : (fromList d ps).Path x y := by
  refine p.within (fun c e => ⟨c,e,id,_,_,InstanceOf.original c,?_⟩)
  cases d <;> exact ⟨Shape.refl _ _,Shape.refl _ _⟩

/-- The left list is replayed starting on the right endpoint.
    The right list is replayed starting on the left endpoint. -/
theorem fork (p : h.Path t x) (q : Red t y) (l : Approx x m) (r : Approx m y)
    (bad : ¬ H x m) : Problem true h y := by
  obtain ⟨_,f,g⟩ := p.across q
  exact ⟨_,_,_,⟨r,l,g.red.eqH.trans f.eqH.symm,
    fun e => bad (f.eqH.trans (g.red.eqH.symm.trans e))⟩,g,f⟩

theorem mirror (p : Red t x) (q : h.Path t y) (l : Approx x m) (r : Approx m y)
    (bad : ¬ H x m) : Problem false h x := by
  obtain ⟨_,f,g⟩ := q.across p
  exact ⟨_,_,_,⟨l,r,g.red.eqH.trans f.eqH.symm,bad⟩,g,f⟩

/-- Each stage is a genuine contraction, followed by descent into
    a child. The new child supports the very same test. -/
theorem again (p : Leads d (fromList d ps) x) :
    ∃ c ∈ ps, ∃ b a t, Fits d c b a ∧
      Route d (fromList d ps) x (ap (lam b) a) ∧
      count d (fromList d ps) (ap (lam b) a) < count d (fromList d ps) (inst b a) ∧
      Tied (inst b a) ∧ Child (inst b a) t ∧ Tied t ∧ Leads d (fromList d ps) t := by
  obtain ⟨b,a,t,w,⟨c,e,f⟩,l,k,j⟩ := p.repeatSite (copied _ _)
  exact ⟨_,e,_,_,_,f,w,l,w.endpoints.2.tied.congr (H.beta _ _),k,j.tied,j⟩

theorem both (p : Serial t ps x) (q : Serial t qs y) (l : Approx x m) (r : Approx m y)
    (bad : ¬ H x m) : Leads true (fromList true ps) y ∧ Leads false (fromList false qs) x :=
  ⟨(fork (given true p) q.red l r bad).leads,(mirror p.red (given false q) l r bad).leads⟩

open FixedOperator

private theorem supply (p : h.Path x y) : h.Path (inst x ident) (inst y ident) := by
  induction p with
  | nil => exact .nil _
  | next f _ i => exact .next (f.mapSub (fun _ => .refl _ _)) i

/-- The lists come just from the two open slices. There is no
    permission to replay either fixed call on that account. -/
theorem slices {l r : Tm} (s : Sol (ap D a)) (m : Turns 2 (ap D a) (ap D b))
    (p : Red a l) (q : Red b r) (i : Approx l z) (j : Approx z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    ∃ v w x y u, Input v ∧ Red a (lam (inst w v)) ∧ Red b (lam (right w)) ∧
      Red (inst w v) x ∧ Red z (lam u) ∧ Red (right w) y ∧ Approx x u ∧ Approx u y ∧
      ∀ ps qs, Serial (inst w v) ps x → Serial (right w) qs y →
        Leads true (fromList true ps) (inst y ident) ∧
        Leads false (fromList false qs) (inst x ident) := by
  obtain ⟨v,w,x,y,u,h,la,lb,f,k,g,t,e⟩ := TwoEvent.slices s m p q i j
  refine ⟨_,_,_,_,_,h,la,lb,f,k,g,t,e,?_⟩
  intro ps qs first last
  have a' := supply (given true first)
  have b' := supply (given false last)
  rw [← diagonal h] at b'
  have ne : ¬ H (inst x ident) (inst u ident) := by
    intro c
    exact bad (((la.trans f.lam).apR.trans (Growth.crossing _).red).eqH.trans
      (c.trans (k.apR.trans (Growth.crossing _).red).eqH.symm))
  exact ⟨(fork a' b'.red (t.plug (.refl _ _)) (e.plug (.refl _ _)) ne).leads,
    (mirror a'.red b' (t.plug (.refl _ _)) (e.plug (.refl _ _)) ne).leads⟩

/-- The same two lists in structural order for a backward event. -/
theorem backward {l r : Tm} (s : Sol (ap D a)) (m : Turns 2 (ap D b) (ap D a))
    (p : Red a l) (q : Red b r) (i : Approx l z) (j : Approx z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    ∃ v w x y u, Input v ∧ Red a (lam (right w)) ∧ Red b (lam (inst w v)) ∧
      Red (right w) x ∧ Red z (lam u) ∧ Red (inst w v) y ∧ Approx x u ∧ Approx u y ∧
      ∀ ps qs, Serial (right w) ps x → Serial (inst w v) qs y →
        Leads true (fromList true ps) (inst y ident) ∧
        Leads false (fromList false qs) (inst x ident) := by
  have k : Below a b := Directed.below ⟨_,_,p,q,approxTrans i j⟩
  obtain ⟨_,v,t,w,h,g,rfl,f⟩ := body (s.back m.red) m (.inr k)
  have other : Red b (lam (inst w v)) := g.red.trans
    ((feedStep v t).trans (f.apL.trans (.beta _ _))).lam
  have left : Red (inst t ident) (lam (right w)) := f.mapSub (fun _ => .refl _)
  obtain ⟨_,_,_,e,o,n,m',l'⟩ := refineInterval p i j q left other
  obtain ⟨x,rfl,ex⟩ := Guard.splitLam e
  obtain ⟨y,rfl,ny⟩ := Guard.splitLam n
  have live := s.fwd ((left.trans e).apR)
  have live' : Sol (lam x) := (live.fwd (.beta _ _)).left
  cases m' with
  | erase dead => exact (dead live').elim
  | @abs _ u mx =>
    cases l' with
    | erase dead => exact (dead ((Shape.abs mx).sol live')).elim
    | abs ly =>
      refine ⟨_,_,_,_,_,h,left,other,ex,o,ny,mx,ly,?_⟩
      intro ps qs first last
      have a' := supply (given true first)
      have b' := supply (given false last)
      rw [diagonal h] at b'
      have ne : ¬ H (inst x ident) (inst u ident) := by
        intro c
        exact bad (((left.trans e).apR.trans (Growth.crossing _).red).eqH.trans
          (c.trans (o.apR.trans (Growth.crossing _).red).eqH.symm))
      exact ⟨(fork a' b'.red (mx.plug (.refl _ _)) (ly.plug (.refl _ _)) ne).leads,
        (mirror a'.red b' (mx.plug (.refl _ _)) (ly.plug (.refl _ _)) ne).leads⟩

end RangeH.Marks.Clock.TwoEvent.Sites
