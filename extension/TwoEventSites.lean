import extension.TwoEventWeight

/- One path is restricted. At every stage keep an actual structural
   middle in a different H-class. The other path is unrestricted. -/
namespace RangeH.Marks.Clock.TwoEvent.Sites
open Tm Frontier Minimum

variable {x y z u t m a b f r c : Tm} {d : Bool} {h : Rule}

/-- True when the restricted path starts at the top of the interval. -/
def Edge (d : Bool) (x y : Tm) := if d then Approx y x else Approx x y

def Copies (d : Bool) (h : Rule) := if d then h.Down else h.Up

structure Gap (d : Bool) (x m y : Tm) : Prop where
  first : Edge d x m
  last : Edge d m y
  equal : H x y
  strict : ¬ H x m

def Problem (d : Bool) (h : Rule) (x : Tm) :=
  ∃ m y z, Gap d x m y ∧ h.Path x z ∧ Red y z

/-- One may take further permitted steps before the interval begins. -/
def Leads (d : Bool) (h : Rule) (x : Tm) := ∃ t, h.Path x t ∧ Problem d h t

theorem Problem.leads (p : Problem d h x) : Leads d h x := ⟨_,.nil _,p⟩

theorem Leads.back (p : Leads d h y) (q : h.Path x y) : Leads d h x := by
  obtain ⟨_,r,k⟩ := p
  exact ⟨_,q.trans r,k⟩

theorem Gap.tied (p : Gap d x m y) : Tied x := by
  have l := p.first
  have r := p.last
  cases d with
  | true => exact ⟨_,(Below.eq p.equal).trans (Directed.below ⟨_,_,.refl _,.refl _,r⟩),
      Directed.below ⟨_,_,.refl _,.refl _,l⟩,p.strict⟩
  | false => exact ⟨_,Directed.below ⟨_,_,.refl _,.refl _,l⟩,
      (Directed.below ⟨_,_,.refl _,.refl _,r⟩).trans (.eq p.equal.symm),p.strict⟩

theorem Leads.tied (p : Leads d h x) : Tied x := by
  obtain ⟨_,q,_,_,_,e,_⟩ := p
  exact e.tied.congr q.red.eqH.symm

private theorem Edge.copy (l : Edge d x y) (k : Copies d h) (p : h.Path x z) :
    ∃ t, h.Path y t ∧ Edge d z t := by
  cases d with
  | true =>
    obtain ⟨_,q,r,_⟩ := p.copy k l
    exact ⟨_,q,r⟩
  | false =>
    obtain ⟨_,q,r,_⟩ := p.copyUp k l
    exact ⟨_,q,r⟩

theorem Gap.slide (l : Gap d x m y) (k : Copies d h) (p : h.Path x z) (q : Red y z) :
    Problem d h z := by
  obtain ⟨_,s,i⟩ := l.first.copy k p
  obtain ⟨_,w,j⟩ := l.last.copy k s
  obtain ⟨_,r,e⟩ := w.across q
  exact ⟨_,_,_,⟨i,j,e.red.eqH.trans r.eqH.symm,
    fun a => l.strict (p.red.eqH.trans (a.trans s.red.eqH.symm))⟩,e,r⟩

inductive Child : Tm → Tm → Prop where
  | left (f a : Tm) : Child (ap f a) f
  | right (f a : Tm) : Child (ap f a) a
  | body (b : Tm) : Child (lam b) b

private theorem Edge.live (l : Edge d x y) (p : Edge d y z) (s : Sol x) (t : Sol z) :
    Sol y := by
  cases d with
  | false => exact (show Approx x y from l).sol s
  | true => exact (show Approx z y from p).sol t

private theorem Edge.count {i j} (l : Edge d x y) (s : Sol x) (t : Sol y)
    (p : Complete i x z) (q : Complete j y u) : i = j := by
  cases d with
  | false => exact (p.transport q l s).1
  | true => exact (q.transport p l t).1.symm

private theorem Edge.app (l : Edge d (ap f a) y) (s : Sol (ap f a)) (t : Sol y) :
    ∃ g b, y = ap g b ∧ Edge d f g ∧ Edge d a b := by
  cases d <;> simp only [Edge, Bool.false_eq_true, ↓reduceIte] at l ⊢
  · cases l with
    | erase k => exact (k s).elim
    | app i j => exact ⟨_,_,rfl,i,j⟩
  cases l with
  | erase k => exact (k t).elim
  | app i j => exact ⟨_,_,rfl,i,j⟩

private theorem Edge.lam (l : Edge d (lam a) y) (s : Sol (lam a)) (t : Sol y) :
    ∃ b, y = lam b ∧ Edge d a b := by
  cases d <;> simp only [Edge, Bool.false_eq_true, ↓reduceIte] at l ⊢
  · cases l with
    | erase k => exact (k s).elim
    | abs i => exact ⟨_,rfl,i⟩
  cases l with
  | erase k => exact (k t).elim
  | abs i => exact ⟨_,rfl,i⟩

/-- If the complete run does not shorten, the failure already
    belongs to an immediate child with the same restriction. -/
theorem Gap.descend {n} (l : Gap d x m y) (p : h.Path x z) (q : Red y z)
    (v : Complete n x t) (w : Complete n z u) : ∃ a, Child x a ∧ Problem d h a := by
  have sx := l.tied.live
  have sy := l.equal.sol sx
  have sm := l.first.live l.last sx sy
  cases x with
  | v i =>
    have e : m = Tm.v i := by
      have j := l.first
      cases d <;> simp only [Edge,Bool.false_eq_true,↓reduceIte] at j <;> cases j <;>
        first | rfl | contradiction
    exact (l.strict (e ▸ H.refl _)).elim
  | lam b =>
    obtain ⟨_,rfl,i⟩ := l.first.lam sx sm
    obtain ⟨_,rfl,j⟩ := l.last.lam sm sy
    obtain ⟨_,rfl,a⟩ := p.under
    obtain ⟨_,eq,c⟩ := Guard.splitLam q
    cases eq
    exact ⟨_,.body _,_,_,_,⟨i,j,a.red.eqH.trans c.eqH.symm,
      fun k => l.strict (.abs k)⟩,a,c⟩
  | ap f a =>
    obtain ⟨g,b,rfl,i,j⟩ := l.first.app sx sm
    obtain ⟨_,_,rfl,e,c⟩ := l.last.app sm sy
    obtain ⟨_,_,vm⟩ := completeExists sm
    obtain ⟨_,_,vy⟩ := completeExists sy
    have eq := (l.first.count sx sm v vm).trans (l.last.count sm sy vm vy)
    subst_vars
    obtain ⟨_,_,rfl,pf,pa⟩ := p.separate sx v w
    obtain ⟨_,_,eq,qf,qa⟩ := (vy.project sy q w).2.2 rfl rfl
    cases eq
    by_cases k : H f g
    · exact ⟨_,.right _ _,_,_,_,⟨j,c,pa.red.eqH.trans qa.eqH.symm,
        fun d => l.strict (.app k d)⟩,pa,qa⟩
    exact ⟨_,.left _ _,_,_,_,⟨i,e,pf.red.eqH.trans qf.eqH.symm,k⟩,pf,qf⟩

/- Count just the connected part containing the root in which
    each subterm still admits the same restricted problem. -/
open Classical in
noncomputable def count (d : Bool) (h : Rule) : Tm → Nat
  | v i => if Leads d h (v i) then 1 else 0
  | lam b => if Leads d h (lam b) then count d h b + 1 else 0
  | ap f a => if Leads d h (ap f a) then count d h f + count d h a + 1 else 0

theorem positive : 0 < count d h x ↔ Leads d h x := by
  cases x <;> rw [count] <;> split <;> simp_all

private theorem under (s : Leads d h (lam b)) :
    count d h (lam b) = count d h b + 1 := by rw [count,if_pos s]

private theorem app (s : Leads d h (ap f a)) :
    count d h (ap f a) = count d h f + count d h a + 1 := by rw [count,if_pos s]

theorem Child.less (p : Child x a) (s : Leads d h x) : count d h a < count d h x := by
  cases p <;> first | (rw [app s]; omega) | (rw [under s]; omega)

private theorem branch (p : 1 < count d h x) : ∃ t, Child x t ∧ Leads d h t := by
  cases x with
  | v => rw [count] at p; split at p <;> omega
  | lam =>
    rw [count] at p
    exact ⟨_,.body _,positive.mp (by split at p <;> omega)⟩
  | ap f a =>
    rw [count] at p
    by_cases k : 0 < count d h f
    · exact ⟨_,.left _ _,positive.mp k⟩
    exact ⟨_,.right _ _,positive.mp (by split at p <;> omega)⟩

/-- Descent uses only permitted reductions and children.
    Every intermediate term leads to a restricted problem. -/
inductive Route (d : Bool) (h : Rule) : Tm → Tm → Prop where
  | start {x : Tm} : Leads d h x → Route d h x x
  | step {x y z : Tm} : Route d h x y → h.Path y z → Leads d h z → Route d h x z
  | down {x y z : Tm} : Route d h x y → Child y z → Leads d h z → Route d h x z

theorem Route.endpoints (p : Route d h x y) : Leads d h x ∧ Leads d h y := by
  induction p with
  | start a => exact ⟨a,a⟩
  | step _ _ b i | down _ _ b i => exact ⟨i.1,b⟩

theorem Route.trans (p : Route d h x y) (q : Route d h y z) : Route d h x z := by
  induction q with
  | start => exact p
  | step _ r s i => exact .step i r s
  | down _ r s i => exact .down i r s

def Site (d : Bool) (h : Rule) (x : Tm) :=
  ∃ b a, Route d h x (ap (lam b) a) ∧ h.use b a ∧
    count d h (ap (lam b) a) < count d h (inst b a)

theorem Site.leads (p : Site d h x) : Leads d h x := by
  obtain ⟨_,_,w,_⟩ := p
  exact w.endpoints.1

private theorem prepend (p : Route d h x y) (e : Site d h y) : Site d h x := by
  obtain ⟨_,_,w,r,k⟩ := e
  exact ⟨_,_,p.trans w,r,k⟩

private theorem riseAlong (p : h.Dev x y) (k : count d h x < count d h y) :
    Site d h x := by
  induction p with
  | var => omega
  | abs p i =>
    have e := positive.mp (Nat.zero_lt_of_lt k)
    have t := e.back (Rule.Dev.abs p).path
    rw [under t,under e] at k
    have j := i (by omega)
    exact prepend (.down (.start t) (.body _) j.leads) j
  | @app f g a b p q i j =>
    have e := positive.mp (Nat.zero_lt_of_lt k)
    have t := e.back (Rule.Dev.app p q).path
    rw [app t,app e] at k
    by_cases v : count d h f < count d h g
    · have s := i v
      exact prepend (.down (.start t) (.left _ _) s.leads) s
    have s := j (by omega)
    exact prepend (.down (.start t) (.right _ _) s.leads) s
  | @beta b c a z u p q i j =>
    have e := positive.mp (Nat.zero_lt_of_lt k)
    have r := h.step u p.par q.par
    have v := e.back (Rule.Dev.beta r (Rule.Dev.refl _ _) (.refl _ _)).path
    have w := (Rule.Dev.app (Rule.Dev.abs p) q).path
    have t := v.back w
    by_cases l : count d h (ap (lam c) z) < count d h (inst c z)
    · exact ⟨_,_,.step (.start t) w v,r,l⟩
    rw [app t] at k
    rw [app v] at l
    by_cases f : count d h a < count d h z
    · have s := j f
      exact prepend (.down (.start t) (.right _ _) s.leads) s
    have inc : count d h (lam b) < count d h (lam c) := by omega
    have ec := positive.mp (Nat.zero_lt_of_lt inc)
    have eb := ec.back (Rule.Dev.abs p).path
    rw [under eb,under ec] at inc
    have s := i (by omega)
    exact prepend (.down (.down (.start t) (.left _ _) eb) (.body _) s.leads) s

private theorem rise (p : h.Path x y) (k : count d h x < count d h y) : Site d h x := by
  induction p with
  | nil => omega
  | @next x u y r _ i =>
    by_cases l : count d h x < count d h u
    · exact riseAlong r l
    have e := i (by omega)
    have f := e.leads
    exact prepend (.step (.start (f.back r.path)) r.path f) e

theorem Leads.find (s : Leads d h x) (k : Copies d h) : Site d h x := by
  obtain ⟨_,i,p⟩ := s
  let F t := Route d h x t ∧ Problem d h t
  have start := Route.step (.start (p.leads.back i)) i p.leads
  obtain ⟨v,⟨j,w⟩,min⟩ := chooseNat (count d h) F ⟨start,p⟩
  let G n := ∃ t u, F t ∧ count d h t ≤ count d h v ∧ Complete n t u
  obtain ⟨n,_,run⟩ := completeExists w.leads.tied.live
  obtain ⟨m,⟨t,_,⟨f,_,_,z,l,a,b⟩,e,r⟩,low⟩ :=
    chooseNat id G (a := n) ⟨_,_,⟨j,w⟩,Nat.le_refl _,run⟩
  by_cases inc : count d h t < count d h z
  · exact prepend f (rise a inc)
  have nz := l.slide k a b
  obtain ⟨u,_,r'⟩ := completeExists nz.leads.tied.live
  have ge : m ≤ u := low u ⟨_,_,⟨f.step a nz.leads,nz⟩,by omega,r'⟩
  have eq := Nat.le_antisymm ge (r.project l.tied.live a.red r').2.1
  subst u
  obtain ⟨_,c,q⟩ := l.descend a b r r'
  have := c.less f.endpoints.2
  have := min _ ⟨f.down c q.leads,q⟩
  omega

/-- From a failed interval there is an actual permitted firing
    whose contractum immediately offers a further descent. -/
theorem Leads.repeatSite (s : Leads d h x) (k : Copies d h) :
    ∃ b a t, Route d h x (ap (lam b) a) ∧ h.use b a ∧
      count d h (ap (lam b) a) < count d h (inst b a) ∧
      Child (inst b a) t ∧ Leads d h t := by
  obtain ⟨_,_,p,u,l⟩ := s.find k
  have e := positive.mpr p.endpoints.2
  obtain ⟨_,c,r⟩ := branch (Nat.lt_of_le_of_lt e l)
  exact ⟨_,_,_,p,u,l,c,r⟩

end RangeH.Marks.Clock.TwoEvent.Sites
