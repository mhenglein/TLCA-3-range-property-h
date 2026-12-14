import extension.NormalTest

/- Develop a specified class of redexes. Substitution and internal
   reduction keep the class, so the residuals of a development again
   form a development of the same class. -/
namespace RangeH.Marks.Clock
open Tm

structure Rule where
  use : Tm → Tm → Prop
  step : ∀ {b a d t}, use b a → Par b d → Par a t → use d t
  subst : ∀ {b a}, use b a → ∀ s, use (sub (up s) b) (sub s a)

namespace Rule

inductive Dev (g : Rule) : Tm → Tm → Prop where
  | var (i) : Dev g (v i) (v i)
  | app {a b x y} : Dev g a b → Dev g x y → Dev g (ap a x) (ap b y)
  | abs {a b} : Dev g a b → Dev g (lam a) (lam b)
  | beta {b d x y} : g.use b x → Dev g b d → Dev g x y →
      Dev g (ap (lam b) x) (inst d y)

inductive Path (g : Rule) : Tm → Tm → Prop where
  | nil (t) : Path g t t
  | next {t u v} : Dev g t u → Path g u v → Path g t v

variable {a b d u t x y z : Tm} {g h : Rule}

theorem Dev.par (p : g.Dev x y) : Par x y := by
  induction p with
  | var => exact .var _
  | app _ _ i j => exact .ap i j
  | abs _ i => exact .lam i
  | beta _ _ _ i j => exact .beta i j

theorem Dev.refl (g : Rule) (t) : g.Dev t t := by
  induction t with
  | v => exact .var _
  | ap _ _ i j => exact .app i j
  | lam _ i => exact .abs i

theorem Dev.mapRen (p : g.Dev x y) (r) : g.Dev (ren r x) (ren r y) := by
  induction p generalizing r with
  | var => exact .var _
  | app _ _ i j => exact .app (i r) (j r)
  | abs _ i => exact .abs (i _)
  | @beta b d x y e _ _ i j =>
    rw [ren_inst]
    apply Dev.beta _ (i (inc r)) (j r)
    have u := g.subst e (fun k => v (r k))
    have a : up (fun k => v (r k)) = fun k => v (inc r k) := by
      funext k; cases k <;> rfl
    rw [a] at u
    simpa only [← sub_ren,sub_id] using u

theorem Dev.shift {s r} (e : ∀ i, g.Dev (s i) (r i)) : ∀ i, g.Dev (up s i) (up r i)
  | 0 => .var _
  | i+1 => (e i).mapRen _

theorem Dev.mapSub (p : g.Dev x y) {s r} (e : ∀ i, g.Dev (s i) (r i)) :
    g.Dev (sub s x) (sub r y) := by
  induction p generalizing s r with
  | var => exact e _
  | app _ _ i j => exact .app (i e) (j e)
  | abs _ i => exact .abs (i (Dev.shift e))
  | beta l _ _ i j =>
    rw [sub_inst]
    exact .beta (g.subst l _) (i (Dev.shift e)) (j e)

theorem Dev.plug (p : g.Dev b d) (q : g.Dev x y) : g.Dev (inst b x) (inst d y) := by
  apply p.mapSub
  intro i
  cases i with
  | zero => exact q
  | succ => exact .var _

/-- Opposite sides of the square have the same restriction. -/
theorem Dev.cross (p : g.Dev t u) (q : h.Dev t x) :
    ∃ z, h.Dev u z ∧ g.Dev x z := by
  induction p generalizing x with
  | var => cases q; exact ⟨_,.var _,.var _⟩
  | abs _ i =>
    cases q with | abs q =>
    obtain ⟨_,k,w⟩ := i q
    exact ⟨_,.abs k,.abs w⟩
  | app l r i j =>
    cases q with
    | app a b =>
      obtain ⟨_,k,w⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      exact ⟨_,.app k s,.app w t⟩
    | beta e a b =>
      cases l with | abs l =>
      obtain ⟨_,k,w⟩ := i (.abs a)
      obtain ⟨_,s,t⟩ := j b
      cases k with | abs k =>
      cases w with | abs w =>
      exact ⟨_,.beta (h.step e l.par r.par) k s,w.plug t⟩
  | beta e _ _ i j =>
    cases q with
    | app a b =>
      cases a with | abs a =>
      obtain ⟨_,k,w⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      exact ⟨_,k.plug s,.beta (g.step e a.par b.par) w t⟩
    | beta _ a b =>
      obtain ⟨_,k,w⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      exact ⟨_,k.plug s,w.plug t⟩

theorem Dev.path (p : g.Dev t u) : g.Path t u := .next p (.nil _)

theorem Path.red (p : g.Path t u) : Red t u := by
  induction p with
  | nil => exact .refl _
  | next l _ i => exact .step l.par i

theorem Path.trans (p : g.Path t u) (q : g.Path u x) : g.Path t x := by
  induction p with
  | nil => exact q
  | next l _ i => exact .next l (i q)

theorem Path.strip (p : g.Path t u) (q : h.Dev t x) :
    ∃ z, h.Dev u z ∧ g.Path x z := by
  induction p generalizing x with
  | nil => exact ⟨_,q,.nil _⟩
  | next d _ i =>
    obtain ⟨_,k,w⟩ := d.cross q
    obtain ⟨_,s,t⟩ := i k
    exact ⟨_,s,.next w t⟩

theorem Path.cross (p : g.Path t u) (q : h.Path t x) :
    ∃ z, h.Path u z ∧ g.Path x z := by
  induction q generalizing u with
  | nil => exact ⟨_,.nil _,p⟩
  | next d _ i =>
    obtain ⟨_,k,w⟩ := p.strip d
    obtain ⟨_,s,t⟩ := i w
    exact ⟨_,.next k s,t⟩

def any : Rule := ⟨fun _ _ => True, fun _ _ _ => trivial, fun _ _ => trivial⟩

theorem unrestricted (p : Red t u) : any.Path t u := by
  induction p with
  | refl => exact .nil _
  | step d r i =>
    apply Path.next _ i
    clear i r
    induction d with
    | var => exact .var _
    | ap _ _ j k => exact .app j k
    | lam _ j => exact .abs j
    | beta _ _ j k => exact .beta trivial j k

theorem Path.across (p : g.Path t u) (q : Red t x) :
    ∃ z, Red u z ∧ g.Path x z := by
  obtain ⟨_,d,w⟩ := p.cross (unrestricted q)
  exact ⟨_,d.red,w⟩

theorem Path.under (p : g.Path (lam b) t) : ∃ d, t = lam d ∧ g.Path b d := by
  generalize e : lam b = a at p
  induction p generalizing b with
  | nil => exact ⟨_,e.symm,.nil _⟩
  | next l _ i =>
    cases e
    cases l with | abs l =>
    obtain ⟨_,rfl,d⟩ := i rfl
    exact ⟨_,rfl,.next l d⟩

theorem Path.split (p : g.Path (ap a b) t) :
    (∃ x y, t = ap x y ∧ g.Path a x ∧ g.Path b y) ∨
    ∃ d y, g.Path a (lam d) ∧ g.Path b y ∧ g.use d y ∧ g.Path (inst d y) t := by
  generalize e : ap a b = z at p
  induction p generalizing a b with
  | nil => exact .inl ⟨_,_,e.symm,.nil _,.nil _⟩
  | next l r i =>
    cases e
    cases l with
    | app u v =>
      rcases i rfl with ⟨_,_,rfl,k,w⟩|⟨_,_,k,w,q,h⟩
      · exact .inl ⟨_,_,rfl,.next u k,.next v w⟩
      exact .inr ⟨_,_,.next u k,.next v w,q,h⟩
    | beta e h k => exact .inr ⟨_,_,.nil _,.nil _,e,.next (h.plug k) r⟩

theorem Path.app (p : g.Path a b) (q : g.Path x y) : g.Path (ap a x) (ap b y) := by
  have l : g.Path (ap a x) (ap b x) := by
    induction p with
    | nil => exact .nil _
    | next l _ i => exact .next (.app l (.refl _ _)) i
  apply l.trans
  clear l
  induction q with
  | nil => exact .nil _
  | next k _ i => exact .next (.app (.refl _ _) k) i

end Rule

end RangeH.Marks.Clock
