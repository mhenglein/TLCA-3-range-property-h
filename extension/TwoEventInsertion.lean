import extension.TwoEventEscape

/- Pinpoint what increases the number of argument edges to a
   distinguished letter. Only an insertion into a nested argument
   can do so. Work at the actual live substitution. -/
namespace RangeH.Marks.Clock.TwoEvent.Track
open Tm Frontier Words Words.Tree

def depth (p : Addr) := p.count true

@[simp] theorem leftDepth (p : Addr) : depth (false::p) = depth p := by simp [depth]
@[simp] theorem rightDepth (p : Addr) : depth (true::p) = depth p + 1 := by simp [depth]

/-- The free variable with this de Bruijn index occurs at this address. -/
inductive Occurs : Tm → Addr → Nat → Prop where
  | here (i : Nat) : Occurs (v i) [] i
  | under {i p b} : Occurs b p (i+1) → Occurs (lam b) (false::p) i
  | left {i p f} (x) : Occurs f p i → Occurs (ap f x) (false::p) i
  | right {i p x} (f) : Occurs x p i → Occurs (ap f x) (true::p) i

def Holds (k : Addr) (t : Tree) (p : Addr) :=
  Live (raw t) p ∧ ∃ w, At t p w ∧ k ∈ w

variable {k p q : Addr} {w : Words.Word} {t u b x : Tree} {g : Rule} {n : Nat}

private theorem origin {t p w' v} (h : At (add v t) p w') (j : k ∈ w') :
    (k ∈ v ∧ depth p = 0) ∨ ∃ w, At t p w ∧ k ∈ w := by
  induction t generalizing p w' with
  | leaf =>
    cases h
    rcases List.mem_append.mp j with r|r
    · exact .inl ⟨r,rfl⟩
    exact .inr ⟨_,.here ..,r⟩
  | abs _ i =>
    cases h with
    | under h =>
      rcases i h j with ⟨a,b⟩|⟨w,a,b⟩
      · exact .inl ⟨a,by simpa⟩
      exact .inr ⟨_,.under a,b⟩
  | app _ _ i _ =>
    cases h with
    | left h =>
      rcases i h j with ⟨a,b⟩|⟨w,a,b⟩
      · exact .inl ⟨a,by simpa⟩
      exact .inr ⟨_,.left a,b⟩
    | right h => exact .inr ⟨_,.right h,j⟩

private theorem renameBack {r} (h : Holds k (rename r t) p) : Holds k t p := by
  obtain ⟨l,_,a,j⟩ := h
  rw [rawRename] at l
  have live {z : Tm} {r p} (u : Live (ren r z) p) : Live z p := by
    induction z generalizing r p with
    | v => cases u; exact .here _
    | lam _ i => cases u with | under h => exact .under (i h)
    | ap _ _ i j =>
      cases u with
      | left s h => exact .left (Sol.pullRen s) (i h)
      | right s h => exact .right (Sol.pullRen s) (j h)
  refine ⟨live l,_,?_,j⟩
  clear l j
  induction t generalizing r p with
  | leaf => cases a; exact .here ..
  | abs _ i => cases a with | under h => exact .under (i h)
  | app _ _ i j =>
    cases a with
    | left s => exact .left (i s)
    | right s => exact .right (j s)

private theorem pull (s : Nat → Tree) (v : Sol (raw (replace s t))) : Sol (raw t) := by
  rw [rawReplace] at v
  exact Sol.pull v

theorem provenance {s : Nat → Tree} (h : Holds k (replace s t) p) :
    (∃ r, Holds k t r ∧ depth p = depth r) ∨
    ∃ r i q, Live (raw t) r ∧ Occurs (raw t) r i ∧ Holds k (s i) q ∧
      depth p = depth r + depth q := by
  induction t generalizing p s with
  | leaf i w =>
    obtain ⟨l,v,a,b⟩ := h
    rw [replace,rawAdd] at l
    rcases origin a b with ⟨d,e⟩|d
    · exact .inl ⟨_,⟨.here _,_,.here ..,d⟩,e⟩
    exact .inr ⟨_,_,_,.here _,.here _,⟨l,d⟩,by simp [depth]⟩
  | abs b i =>
    obtain ⟨l,_,a,g⟩ := h
    cases l with | under l =>
    cases a with | under a =>
    rcases i (s := Words.lift s) ⟨l,_,a,g⟩ with ⟨_,⟨u,_,w,v⟩,z⟩|⟨_,j,_,w,d,u,o⟩
    · exact .inl ⟨_,⟨.under u,_,.under w,v⟩,by simpa⟩
    cases j with
    | zero =>
      obtain ⟨_,_,y,f⟩ := u
      cases y; cases f
    | succ j =>
      exact .inr ⟨_,_,_,.under w,.under d,renameBack u,by simpa⟩
  | app f a i j =>
    have src := pull s h.1.sol
    obtain ⟨l,_,u,g⟩ := h
    cases l with
    | left _ l =>
      cases u with | left u =>
      rcases i (s := s) ⟨l,_,u,g⟩ with ⟨_,⟨v,_,w,y⟩,z⟩|⟨_,_,_,w,d,v,o⟩
      · exact .inl ⟨_,⟨.left src v,_,.left w,y⟩,by simpa⟩
      exact .inr ⟨_,_,_,.left src w,.left _ d,v,by simpa⟩
    | right _ l =>
      cases u with | right u =>
      rcases j (s := s) ⟨l,_,u,g⟩ with ⟨_,⟨v,_,w,y⟩,z⟩|⟨_,_,_,w,d,v,o⟩
      · exact .inl ⟨_,⟨.right src v,_,.right w,y⟩,by simp [z]⟩
      exact .inr ⟨_,_,_,.right src w,.right _ d,v,by simp; omega⟩

theorem Batch.raw (f : Batch g t u) : g.Dev (Words.raw t) (Words.raw u) := by
  induction f with
  | atom => exact .var _
  | under _ i => exact .abs i
  | pair _ _ i j => exact .app i j
  | fire l _ _ i j => rw [rawPlug]; exact .beta l i j

def Deep (k : Addr) (b x : Tree) :=
  Sol (ap (lam (raw b)) (raw x)) ∧
    ∃ p q, Live (raw b) p ∧ Occurs (raw b) p 0 ∧ 2 ≤ depth p ∧ Holds k x q

/-- An actual contraction in the batch, taken after its two
    subdevelopments. The recorded argument contains the letter. -/
inductive Nested (g : Rule) (k : Addr) : Tree → Tree → Prop where
  | under {a b} : Nested g k a b → Nested g k (abs a) (abs b)
  | left {a b x y} : Nested g k a b → Batch g x y → Nested g k (app a x) (app b y)
  | right {a b x y} : Batch g a b → Nested g k x y → Nested g k (app a x) (app b y)
  | body {b d x y} : g.use (raw b) (raw x) → Nested g k b d → Batch g x y →
      Nested g k (app (abs b) x) (Words.plug d y)
  | arg {b d x y} : g.use (raw b) (raw x) → Batch g b d → Nested g k x y →
      Nested g k (app (abs b) x) (Words.plug d y)
  | here {b d x y} : g.use (raw b) (raw x) → Batch g b d → Batch g x y →
      Deep k d y → Nested g k (app (abs b) x) (Words.plug d y)

theorem Nested.site (e : Nested g k t u) :
    ∃ b x, g.use (raw b) (raw x) ∧ Deep k b x := by
  induction e with
  | under _ i | left _ _ i | right _ _ i | body _ _ _ i | arg _ _ _ i => exact i
  | here e a b d => exact ⟨_,_,g.step e a.raw.par b.raw.par,d⟩

def Before (k : Addr) (t : Tree) (p : Addr) :=
  ∃ q, Holds k t q ∧ depth p ≤ depth q

theorem locate (e : Batch g t u) (d : Holds k u p) :
    Before k t p ∨ Nested g k t u := by
  induction e generalizing p with
  | atom => exact .inl ⟨_,d,Nat.le_refl _⟩
  | under _ i =>
    obtain ⟨s,_,a,j⟩ := d
    cases s with | under s =>
    cases a with | under a =>
    rcases i ⟨s,_,a,j⟩ with ⟨_,⟨w,_,y,v⟩,l⟩|h
    · exact .inl ⟨_,⟨.under w,_,.under y,v⟩,by simpa⟩
    exact .inr (.under h)
  | pair a b i j =>
    have sol := d.1.sol.back (a.raw.par.red.ap b.raw.par.red)
    obtain ⟨s,_,t,r⟩ := d
    cases s with
    | left _ s =>
      cases t with | left t =>
      rcases i ⟨s,_,t,r⟩ with ⟨_,⟨w,_,y,v⟩,l⟩|h
      · exact .inl ⟨_,⟨.left sol w,_,.left y,v⟩,by simpa⟩
      exact .inr (.left h b)
    | right _ s =>
      cases t with | right t =>
      rcases j ⟨s,_,t,r⟩ with ⟨_,⟨w,_,y,v⟩,l⟩|h
      · exact .inl ⟨_,⟨.right sol w,_,.right y,v⟩,by simpa⟩
      exact .inr (.right a h)
  | @fire b t x u o a v i j =>
    have live := d.1.sol
    rw [rawPlug] at live
    have r := live.back (Red.beta _ _)
    have sol := r.back (a.raw.par.red.lam.ap v.raw.par.red)
    unfold Words.plug at d
    rcases provenance d with ⟨_,s,l⟩|⟨z,h,y,w,t',b',f⟩
    · rcases i s with ⟨_,⟨w,_,q,h⟩,p⟩|k
      · exact .inl ⟨_,⟨.left sol (.under w),_,.left (.under q),h⟩,by simp; omega⟩
      exact .inr (.body o k v)
    cases h with
    | succ _ => obtain ⟨_,_,k,l⟩ := b'; cases k; cases l
    | zero =>
      by_cases e : 2 ≤ depth z
      · exact .inr (.here o a v ⟨r,_,_,w,t',e,b'⟩)
      rcases j b' with ⟨_,⟨s,_,m,g⟩,l⟩|q
      · exact .inl ⟨_,⟨.right sol s,_,.right m,g⟩,by simp; omega⟩
      exact .inr (.arg o a q)

/-- A factorization into an initial segment, a layer with the
    specified insertion, and a final segment. -/
def Event (g : Rule) (k : Addr) (n : Nat) (t u : Tree) :=
  ∃ a b i j, i+1+j = n ∧ Travel g i t a ∧ Nested g k a b ∧ Travel g j b u

theorem passage (e : Travel g n t u) (d : Holds k u p) :
    Before k t p ∨ Event g k n t u := by
  induction e with
  | nil => exact .inl ⟨_,d,Nat.le_refl _⟩
  | next a b i =>
    rcases i d with ⟨r,f,j⟩|⟨x,y,s,m,h,l,w,v⟩
    · rcases locate a f with ⟨q,f,q'⟩|z
      · exact .inl ⟨_,f,Nat.le_trans j q'⟩
      exact .inr ⟨_,_,0,_,by omega,.nil _,z,b⟩
    exact .inr ⟨_,_,s+1,m,by omega,.next a l,w,v⟩

theorem Occurs.mono {x y i} (e : Occurs x p i) (s : Live x p) (w : Approx x y) :
    Occurs y p i := by
  induction e generalizing y with
  | here =>
    cases w with
    | erase h => exact (h s.sol).elim
    | var => exact .here _
  | under _ j =>
    cases w with
    | erase h => exact (h s.sol).elim
    | abs w => cases s with | under s => exact .under (j s w)
  | left _ _ j =>
    cases w with
    | erase h => exact (h s.sol).elim
    | app w _ => cases s with | left _ s => exact .left _ (j s w)
  | right _ _ j =>
    cases w with
    | erase h => exact (h s.sol).elim
    | app _ w => cases s with | right _ s => exact .right _ (j s w)

variable {s : Nat → Row} {h : Rule} {m : Nat}

theorem recurrent (a : ∀ i, Ready g h n m (s i) ∧ Follows g h n m (s i) (s (i+1))) :
    ∀ b, ∃ i, b ≤ i ∧ depth (s i).path < depth (s (i+1)).path ∧
      ∃ t u, raw t = (s i).mid ∧ raw u = (s (i+1)).mid ∧
        At t (s i).path [[]] ∧ (∀ j w, At t j w → [] ∈ w → j = (s i).path) ∧
        Holds [] u (s (i+1)).path ∧ Event g [] n t u := by
  intro b
  obtain ⟨i,r,j⟩ := increase a b
  obtain ⟨t,u,_,x,y,f,l,o,w,q⟩ := (a i).2.1.2.2.2
  obtain ⟨_,_,c,_,z,_⟩ := (a (i+1)).1.selected
  have endMark : Holds [] u (s (i+1)).path := ⟨by rw [y]; exact c.live z,_,w,q⟩
  refine ⟨_,r,j,_,_,x,y,f,l,endMark,(passage o endMark).resolve_left ?_⟩
  rintro ⟨p,⟨_,_,e,g⟩,k⟩
  rw [l _ _ e g] at k
  exact Nat.not_lt_of_ge k j

/-- In particular a site on the supplied arm must allow a live
    deeply nested occurrence even before the pruning. -/
def Allows (c : Contraction) :=
  ∃ b x p, InstanceOf c b x ∧ Sol (ap (lam b) x) ∧ Sol x ∧
    Live b p ∧ Occurs b p 0 ∧ 2 ≤ depth p

theorem permitted {ps : List Contraction} (v : Event (Sites.fromList true ps) k n t u) :
    ∃ c ∈ ps, Allows c := by
  obtain ⟨_,_,_,_,_,_,t,_⟩ := v
  obtain ⟨_,_,⟨c,j,_,b,x,f,e,k⟩,a,p,_,l,w,z,d⟩ := t.site
  have m : Approx _ b := e
  have i : Approx _ x := k
  exact ⟨_,j,_,_,_,f,(Shape.app (.abs m) i).sol a,i.sol d.1.sol,
    l.mono m,w.mono l m,z⟩

theorem needed {f l r : Tm} {ps qs} (c : Closed f) (p : Serial (ap f ident) ps l)
    (q : Serial (ap f (v 0)) qs r) (i : Approx l r) (b : ¬ H (ap f ident) (ap f bot)) :
    ∃ c ∈ ps, Allows c := by
  obtain ⟨s,_,_,w⟩ := original c p q i b
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ :=
    recurrent (s := s) (g := Sites.fromList true ps) (h := generated qs)
      (fun j => ⟨(w j).1,(w j).2.1⟩) 0
  exact permitted e

end RangeH.Marks.Clock.TwoEvent.Track
