import extension.TwoEventWords
import extension.TwoEventTransfer
import extension.TwoEventReplay

/- Follow one variable erasure through arbitrary uses of the identity.
   Keep both permissions and the numbers of parallel layers. -/
namespace RangeH.Marks.Clock.TwoEvent.Track
open Tm Frontier Words Words.Tree

inductive Layers (g : Rule) : Nat → Tm → Tm → Prop where
  | nil (x) : Layers g 0 x x
  | next {n x y z} : g.Dev x y → Layers g n y z → Layers g (n+1) x z

variable {g h : Rule} {x y z a b l r : Tm} {n m : Nat} {t u : Tree} {k : Addr}

theorem Layers.path (p : Layers g n x y) : g.Path x y := by
  induction p with
  | nil => exact .nil _
  | next h _ i => exact .next h i

theorem count (p : g.Path x y) : ∃ n, Layers g n x y := by
  induction p with
  | nil => exact ⟨_,.nil _⟩
  | next h _ i => obtain ⟨_,t⟩ := i; exact ⟨_,.next h t⟩

private theorem strip (p : Layers g n x y) (q : h.Dev x z) :
    ∃ w, h.Dev y w ∧ Layers g n z w := by
  induction p generalizing z with
  | nil => exact ⟨_,q,.nil _⟩
  | next d _ i =>
    obtain ⟨_,k,w⟩ := d.cross q
    obtain ⟨_,s,t⟩ := i k
    exact ⟨_,s,.next w t⟩

theorem Layers.cross (p : Layers g n x y) (q : Layers h m x z) :
    ∃ w, Layers h m y w ∧ Layers g n z w := by
  induction q generalizing y with
  | nil => exact ⟨_,.nil _,p⟩
  | next d _ i =>
    obtain ⟨_,k,w⟩ := strip p d
    obtain ⟨_,s,t⟩ := i w
    exact ⟨_,.next k s,t⟩

theorem Layers.up (p : Layers h m x z) (d : h.Up) (e : Approx x y) :
    ∃ w, Layers h m y w ∧ Approx z w := by
  induction p generalizing y with
  | nil => exact ⟨_,.nil _,e⟩
  | next k _ i =>
    obtain ⟨_,a,b⟩ := k.copyUp d e
    obtain ⟨_,r,t⟩ := i b.shape.2
    exact ⟨_,.next a r,t⟩

inductive Batch (g : Rule) : Tree → Tree → Prop where
  | atom (i : Nat) (w : Words.Word) : Batch g (leaf i w) (leaf i w)
  | under {b d : Tree} : Batch g b d → Batch g (abs b) (abs d)
  | pair {f g' x y : Tree} : Batch g f g' → Batch g x y → Batch g (app f x) (app g' y)
  | fire {b d x y : Tree} : g.use (raw b) (raw x) →
      Batch g b d → Batch g x y → Batch g (app (abs b) x) (Words.plug d y)

theorem Batch.step (p : Batch g t u) : Words.Step t u := by
  induction p with
  | atom => exact .atom _ _
  | under _ i => exact .under i
  | pair _ _ i j => exact .pair i j
  | fire _ _ _ i j => exact .fire i j

private theorem lift (p : g.Dev x y) (a : raw t = x) : ∃ u, Batch g t u ∧ raw u = y := by
  induction p generalizing t with
  | var =>
    cases t <;> simp [raw] at a
    subst_vars
    exact ⟨_,.atom _ _,rfl⟩
  | abs _ i =>
    cases t <;> simp [raw] at a
    obtain ⟨_,p,q⟩ := i a
    exact ⟨_,.under p,congrArg lam q⟩
  | app _ _ i j =>
    cases t <;> simp [raw] at a
    obtain ⟨_,p,q⟩ := i a.1
    obtain ⟨_,r,s⟩ := j a.2
    exact ⟨_,.pair p r,congr (congrArg Tm.ap q) s⟩
  | beta h _ _ i j =>
    cases t <;> simp [raw] at a
    rename_i b x
    cases b <;> simp [raw] at a
    obtain ⟨_,p,q⟩ := i a.1
    obtain ⟨_,r,s⟩ := j a.2
    exact ⟨_,.fire (by rw [a.1,a.2]; exact h) p r,by rw [rawPlug,q,s]⟩

private theorem dead (p : Batch g t u) (e : Twin x (erase k t)) (d : ¬ Sol x) :
    ∃ a, g.Dev x a ∧ Twin a (erase k u) := by
  obtain ⟨ss,_,h⟩ := Words.Trace.plan (.next p.step (.nil _))
  exact ⟨_,.refl _ _,.erase d (fun _ s => d (e.flip.sol (((h k).flip.sol s).back
    (planRed ss _))))⟩

theorem Batch.down (p : Batch g t u) (c : g.Down) (e : Twin x (erase k t)) :
    ∃ a, g.Dev x a ∧ Twin a (erase k u) := by
  induction p generalizing x with
  | atom => exact ⟨_,.refl _ _,e⟩
  | under a i =>
    by_cases s : Sol x
    · cases e with
      | erase d => exact (d s).elim
      | abs e =>
        obtain ⟨_,r,t⟩ := i e
        exact ⟨_,.abs r,.abs t⟩
    exact dead (.under a) e s
  | pair a b i j =>
    by_cases s : Sol x
    · cases e with
      | erase d => exact (d s).elim
      | app e h =>
        obtain ⟨_,r,t⟩ := i e
        obtain ⟨_,u,w⟩ := j h
        exact ⟨_,.app r u,.app t w⟩
    exact dead (.pair a b) e s
  | @fire b d y z h a v i j =>
    by_cases s : Sol x
    · cases e with
      | erase f => exact (f s).elim
      | app f l =>
        cases f with
        | erase w => exact (w s.left).elim
        | abs u =>
          obtain ⟨_,r,t⟩ := i u
          obtain ⟨_,o,w⟩ := j l
          have p := c (approxTrans (forgetTwin u) (pruning _ _))
            (approxTrans (forgetTwin l) (pruning _ _)) s h
          exact ⟨_,.beta p r o,Twin.trans (t.plug w) (erasePlug _ _ _).flip⟩
    exact dead (.fire h a v) e s

inductive Travel (g : Rule) : Nat → Tree → Tree → Prop where
  | nil (t : Tree) : Travel g 0 t t
  | next {n : Nat} {t u v : Tree} : Batch g t u → Travel g n u v → Travel g (n+1) t v

theorem Travel.trace (e : Travel g n t u) : Trace t u := by
  induction e with
  | nil => exact .nil _
  | next p _ i => exact .next p.step i

theorem Layers.down (p : Layers g n x y) (d : g.Down) (e : raw t = x)
    (l : Twin a (erase k t)) :
    ∃ u z, Travel g n t u ∧ raw u = y ∧ Layers g n a z ∧ Twin z (erase k u) := by
  induction p generalizing t a with
  | nil => exact ⟨_,_,.nil _,e,.nil _,l⟩
  | next h _ i =>
    obtain ⟨_,s,r⟩ := lift h e
    obtain ⟨_,w,b⟩ := s.down d l
    obtain ⟨_,_,o,m,v,q⟩ := i r b
    exact ⟨_,_,.next s o,m,.next w v,q⟩

end RangeH.Marks.Clock.TwoEvent.Track
