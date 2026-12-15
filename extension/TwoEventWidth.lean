import extension.TwoEventInsertion

/- Unbounded live argument depth is necessary on the common
   targets. Reach each one by either of the two rules. -/
namespace RangeH.Marks.Clock.TwoEvent.Track
open Tm Frontier Words

variable {x y z t u f a b : Tm} {g h : Rule} {k n : Nat}

def Bound (n : Nat) (x : Tm) := ∀ p, Live x p → depth p ≤ n

theorem finite (t) : ∃ n, Bound n t := by
  induction t with
  | v => exact ⟨0,by intro p d; cases d; exact Nat.le_refl _⟩
  | lam _ i =>
    obtain ⟨a,h⟩ := i
    exact ⟨a,by intro p d; cases d with | under r => simpa using h _ r⟩
  | ap _ _ i j =>
    obtain ⟨a,h⟩ := i
    obtain ⟨b,w⟩ := j
    refine ⟨a+b+1,?_⟩
    intro p d
    cases d with
    | left _ r => have := h _ r; rw [leftDepth]; omega
    | right _ r => have := w _ r; rw [rightDepth]; omega

theorem Bound.prune (b : Bound n y) (l : Approx x y) : Bound n x :=
  fun p h => b p (h.mono l)

theorem Bound.possible (b : Bound n x) (m : n ≤ k) : Bound k x :=
  fun p h => Nat.le_trans (b p h) m

def Flat (g : Rule) :=
  ∀ ⦃b a⦄, g.use b a → Sol (ap (lam b) a) → ∀ p q, Live b p → Occurs b p 0 →
    Live a q → depth p ≤ 1 ∨ depth q = 0

private theorem root (k : Flat g) (l : g.use b a)
    (v : Bound n (ap (lam b) a)) : Bound n (inst b a) := by
  intro p d
  have s := d.sol.back (Red.beta b a)
  let t := Words.plug (name [] b) (name [] a)
  have r : raw t = inst b a := by simp [t,rawPlug,named]
  rw [← r] at d
  have u : Full t := keepPlug (named ..).2 (named ..).2
  obtain ⟨w,e,h⟩ := read u d
  obtain ⟨j,y⟩ := List.exists_mem_of_ne_nil w h
  have m : Holds j t p := ⟨d,_,e,y⟩
  unfold t Words.plug at m
  rcases provenance m with ⟨p,⟨e,_⟩,i⟩|⟨z,h,r,w,b',x,f⟩
  · rw [(named ..).1] at e
    simpa [i] using v _ (.left s (.under e))
  cases h with
  | succ _ => obtain ⟨_,_,q,t⟩ := x; cases q; cases t
  | zero =>
    have a' : Live (raw (name [] a)) r := x.1
    rw [(named ..).1] at a' w b'
    rcases k l s _ _ w b' a' with z|z
    · have t := v _ (.right s a')
      rw [rightDepth] at t
      omega
    simpa [f,z] using v _ (.left s (.under w))

private theorem both {w : Tm} (p : Red f a) (q : Red x w)
    (l : ∀ m, Bound m f → Bound m a) (r : ∀ m, Bound m x → Bound m w)
    (v : Bound n (ap f x)) : Bound n (ap a w) := by
  intro z d
  have t := d.sol.back (p.ap q)
  cases d with
  | left _ h =>
    rw [leftDepth]
    exact l n (fun _ e => by simpa using v _ (.left t e)) _ h
  | right _ h =>
    have b : ∀ j, Live x j → depth j + 1 ≤ n := fun j g => by simpa using v _ (.right t g)
    obtain ⟨j,u⟩ := Words.anyLive (h.sol.back q)
    have := b j u
    have d := r (n-1) (fun _ e => by have := b _ e; omega) _ h
    rw [rightDepth]
    omega

private theorem binder (_ : Red x y) (k : ∀ m, Bound m x → Bound m y)
    (v : Bound n (lam x)) : Bound n (lam y) := by
  intro z d
  cases d with
  | under w =>
    rw [leftDepth]
    exact k n (fun _ e => by simpa using v _ (.under e)) _ w

theorem Flat.dev (h : Flat g) (l : g.Dev x y) (v : Bound n x) : Bound n y := by
  induction l generalizing n with
  | var => exact v
  | abs p i => exact binder p.par.red (fun _ => i) v
  | app p q i j => exact both p.par.red q.par.red (fun _ => i) (fun _ => j) v
  | beta l p q i j =>
    apply root h (g.step l p.par q.par)
    exact both p.par.red.lam q.par.red (fun _ => binder p.par.red (fun _ => i)) (fun _ => j) v

theorem Flat.path (h : Flat g) (l : g.Path x y) (v : Bound n x) : Bound n y := by
  induction l with
  | nil => exact v
  | next p _ i => exact i (h.dev p v)

structure SpanRow (g h : Rule) where
  low : Tm
  high : Tm
  target : Tm
  fail : Rule.Fails g h low high target

private theorem more (k : h.Down) (s : SpanRow g h) :
    ∃ t : SpanRow g h, t.high = s.target ∧ h.Path s.low t.low := by
  obtain ⟨_,r,t,u⟩ := s.fail.1.2.2.copy k s.fail.1.1
  obtain ⟨_,d,j⟩ := r.cross s.fail.1.2.1
  exact ⟨⟨_,_,_,⟨t,d,j⟩,fun w => s.fail.2 (u w)⟩,rfl,r⟩

theorem continued (k : h.Down) (p : Rule.Problem g h y) :
    ∃ s : Nat → SpanRow g h, (s 0).high = y ∧
      (∀ i, (s (i+1)).high = (s i).target ∧ h.Path (s i).low (s (i+1)).low) ∧
      (∀ n, ∃ a, ∀ i, a ≤ i → ¬ Bound n (s i).high) := by
  obtain ⟨x,z,w⟩ := p
  let s : Nat → SpanRow g h :=
    Nat.rec ⟨x,y,z,w⟩ (fun _ r => Classical.choose (more k r))
  have e (i) : (s (i+1)).high = (s i).target ∧ h.Path (s i).low (s (i+1)).low :=
    Classical.choose_spec (more k (s i))
  refine ⟨s,rfl,e,fun n => ?_⟩
  have d : Diagram (fun i => (s i).low) (fun i => (s i).high) :=
    diagram (fun i => (s i).fail.1.1) (fun i => (e i).2.red)
      (fun i => by rw [(e i).1]; exact (s i).fail.1.2.1.red)
  obtain ⟨a,v⟩ := d.stabilizes (n+1)
  refine ⟨a,fun i l b => ?_⟩
  obtain ⟨p,u,m⟩ := extra (s i).fail.1.1 (fun t => (s i).fail.2 ⟨0,t⟩)
  exact m (v i l p (Nat.lt_succ_of_le (b _ u)) u)

theorem single (l : Approx x y) (p : g.Path x t) (q : h.Path y u)
    (r : Approx u t) (k : h.Down) (c : Flat g ∨ Flat h) : Sync x y ∧ Sync u t := by
  apply Classical.byContradiction
  intro no
  obtain ⟨s,_,j,m⟩ := continued k (Rule.close l p q r k no)
  obtain ⟨n,b⟩ := finite (s 0).high
  have v (i) : Bound n (s i).high := by
    induction i with
    | zero => exact b
    | succ i a =>
      rw [(j i).1]
      rcases c with c|c
      · exact c.path (s i).fail.1.2.1 (a.prune (s i).fail.1.1)
      exact c.path (s i).fail.1.2.2 a
  obtain ⟨a,d⟩ := m n
  exact d a (Nat.le_refl _) (v a)

end RangeH.Marks.Clock.TwoEvent.Track
