import extension.GuardedCopies
import extension.Register

/- One fixed delay works against every rule that satisfies the
   hypotheses. In particular, a term with cofinal restricted
   reductions has no distinct mutually comparable partner. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard Code

namespace Rule

variable {g : Rule} {a b t u x y z : Tm}

theorem escape (l : Below a b) (r : Below b a) (ne : ¬ H a b) :
    ∃ c, 0 < c ∧ ∀ n w, Red (passes (n+c) a) w →
      ∀ g : Rule, g.Down → g.Bounded → ∀ z, g.Path (passes n a) z → ¬ Approx w z := by
  obtain ⟨_,_,_,u,v,t,e,d⟩ := sandwich l r
  obtain ⟨c,p⟩ := t.cofinal
  have budget := p.trans (passesMono (passRed a) c)
  refine ⟨c+1,Nat.zero_lt_succ _,?_⟩
  intro n w h g k j z s a'
  obtain ⟨x,y,f,q,i,m⟩ := repeatInterval u v e d budget n h
  have mid := approxTrans m a'
  have eq := (either k j (.refl _ _) s.red f (approxTrans i mid) (.inl s)).2.interval i mid
  exact ne (((passesRed _ _).trans f).eqH.trans
    (eq.eqH.trans ((passesRed _ _).trans q).eqH.symm))

def Cofinal (g : Rule) (a : Tm) := ∀ ⦃t⦄, Red a t → ∃ z, g.Path a z ∧ Red t z

theorem Cofinal.separate (h : g.Cofinal a) (k : g.Down) (w : g.Bounded)
    (l : Below a b) (r : Below b a) : H a b := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨c,_,e⟩ := escape l r ne
  obtain ⟨z,s,t⟩ := h (passesRed a (0+c))
  exact e 0 z t g k w z s (.refl _ _)

theorem Cofinal.red (h : g.Cofinal a) (p : Red a b) : g.Cofinal b := by
  intro t q
  obtain ⟨_,s,v⟩ := h (p.trans q)
  obtain ⟨_,m,n⟩ := s.across p
  exact ⟨_,n,v.trans m⟩

theorem cofinalOfPasses (h : ∀ n, ∃ z, g.Path a z ∧ Red (passes n a) z) : g.Cofinal a := by
  intro t r
  obtain ⟨n,p⟩ := r.cofinal
  obtain ⟨_,s,d⟩ := h n
  exact ⟨_,s,p.trans d⟩

theorem normalCofinal (g : Rule) (h : OneRedex.Normal a) : g.Cofinal a := by
  intro t r
  induction r with
  | refl => exact ⟨_,.nil _,.refl _⟩
  | step p _ i => cases NormalTest.fixed h p; exact i h

theorem Path.abs (p : g.Path a b) : g.Path (lam a) (lam b) :=
  Context.path (.abs .hole) p

theorem Path.wk (p : g.Path a b) : g.Path (RangeH.wk a) (RangeH.wk b) := by
  induction p with
  | nil => exact .nil _
  | next d _ i => exact .next (d.mapRen Nat.succ) i

theorem Path.box (p : g.Path a b) (q : g.Path x y) :
    g.Path (Guard.box a x) (Guard.box b y) :=
  ((Path.app (.nil _) p.wk).app q.wk).abs

end Rule

namespace Copies
open Rule
variable {a b : Tm}

theorem mapUnrolled {g : Rule} (p : g.Path a b) (n) :
    g.Path (unrolled a n) (unrolled b n) := by
  induction n with
  | zero =>
    have u : g.Path (program a) (program b) := (Path.box (.nil _) p.wk).abs
    exact u.app u
  | succ _ i => exact i.box p

private theorem passBox (a b) : pass (box a b) = box (pass a) (pass b) := by
  change lam (ap (ap (v 0) (pass (ren Nat.succ a))) (pass (ren Nat.succ b))) = _
  rw [Register.passRen,Register.passRen]
  rfl

theorem develop (a n) : pass (unrolled a n) = unrolled (pass a) (n+1) := by
  induction n with
  | zero =>
    change inst (pass (output a)) (lam (pass (output a))) = box (stream (pass a)) (pass a)
    have e : pass (output a) = output (pass a) := by
      rw [output,passBox,wk,Register.passRen]
      rfl
    rw [e]
    change inst (output (pass a)) (program (pass a)) = _
    rw [inst,output,boxSub,show sub (push (program (pass a)) v) (wk (pass a)) = pass a from
      inst_wk _ _]
    rfl
  | succ n i => rw [unrolled,passBox,i]; rfl

theorem stage (a n) : passes n (stream a) = unrolled (passes n a) n := by
  induction n with
  | zero => rfl
  | succ n i =>
    rw [show n+1 = 1+n by omega,passesSum,passesSum,i]
    rw [Nat.add_comm 1 n]
    exact develop _ _

theorem cofinal (h : frames.Cofinal a) : frames.Cofinal (stream a) := by
  apply cofinalOfPasses
  intro n
  obtain ⟨b,p,q⟩ := h (passesRed a n)
  rw [stage]
  have r : frames.Path (stream a) (unrolled a n) := unfoldMany .hole _ _
  exact ⟨_,r.trans (mapUnrolled p n),(mapUnrolled (unrestricted q) n).red⟩

end Copies

end RangeH.Marks.Clock
