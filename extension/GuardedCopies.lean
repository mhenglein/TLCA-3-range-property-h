import extension.Offers

/- Ordinary contractions, and repeated production of a copy below
   a binder. The contexts and the two payloads may be open. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard Code Rule

variable {g : Rule} {a b x y z t u : Tm} {ps qs : List Contraction}

theorem Context.dev (C : Context) (e : g.Dev t u) :
    g.Dev (C.atTerm t) (C.atTerm u) := by
  induction C with
  | hole => exact e
  | abs _ i => exact .abs i
  | left _ _ i => exact .app i (.refl _ _)
  | right _ _ i => exact .app (.refl _ _) i

theorem Context.path (C : Context) (e : g.Path t u) :
    g.Path (C.atTerm t) (C.atTerm u) := by
  induction e with
  | nil => exact .nil _
  | next d _ i => exact .next (C.dev d) i

theorem Serial.within (l : Serial x ps t) (e : ∀ p ∈ ps, g.use p.body p.arg) :
    g.Path x t := by
  induction l with
  | nil => exact .nil _
  | cons p _ i =>
    have k : g.use p.body p.arg := e p List.mem_cons_self
    exact .next (p.ctx.dev (.beta k (.refl _ _) (.refl _ _)))
      (i fun q h => e _ (List.mem_cons_of_mem _ h))

theorem Disagree.outside (d : Disagree x y t u) (k : g.Down) (w : g.Bounded)
    (l : Serial x ps t) (r : Serial y qs u) :
    (∃ p ∈ ps, ¬ g.use p.body p.arg) ∧ (∃ p ∈ qs, ¬ g.use p.body p.arg) := by
  obtain ⟨a,b,c,e,h⟩ := d
  have z := Rule.either k w a b c e
  constructor
  · exact Classical.byContradiction fun s => h (z (.inl (l.within (fun p m =>
      Classical.byContradiction fun f => s ⟨p,m,f⟩))))
  exact Classical.byContradiction fun s => h (z (.inr (r.within (fun p m =>
    Classical.byContradiction fun f => s ⟨p,m,f⟩))))

theorem framesInterval (p : Red t u) (q : Red t x) (l : Approx x y) (r : Approx y u)
    (e : frames.Path t u ∨ frames.Path t x) : Sync x y ∧ H x y := by
  have h := (framesAgree (.refl _ _) p q (approxTrans l r) e).2.interval l r
  exact ⟨h,h.eqH⟩

namespace Copies

theorem duplicateStep (a) : frames.Dev (duplicate a) (box a a) := by
  have k : frames.use (box (v 0) (v 0)) a := by
    refine ⟨.plain,.abs ?_,.inl rfl⟩
    exact .app (.app (.var (by decide))) (.app (.var (by decide))
      (.idle (.var (by decide))) (.slot 1)) (.slot 1)
  have e := Dev.beta k (Dev.refl _ _) (Dev.refl _ _)
  rw [inst,boxSub] at e
  exact e

theorem eraseStep (a b) : frames.Dev (ap (lam (wk b)) a) b := by
  have k : frames.use (wk b) a := ⟨.plain,.idle (.unused _),.inl rfl⟩
  have e := Dev.beta k (Dev.refl _ _) (Dev.refl _ _)
  rw [inst_wk] at e
  exact e

theorem feedStep (b d : Tm) (h : Frame .plain 0 (lam b))
    (e : Frame .apply 0 d) : frames.Dev (ap (lam (ap (v 0) d)) (lam (lam b)))
      (ap (lam (lam b)) (inst d (lam (lam b)))) := by
  have k : frames.use (ap (v 0) d) (lam (lam b)) :=
    ⟨.apply,.call rfl e,.inr (.inr ⟨_,rfl,h⟩)⟩
  exact .beta k (.refl _ _) (.refl _ _)

def output (a : Tm) := box (ap (v 0) (v 0)) (wk a)
def program (a : Tm) := lam (output a)
def stream (a : Tm) := ap (program a) (program a)

theorem body (a) : Frame .self 0 (output a) := by
  apply Frame.abs
  apply Frame.app (.app (.var (by decide)))
  · exact .app (.var (by decide)) (.idle (.var (by decide))) (.copy rfl (.refl _ _))
  exact .idle (Idle.unused _).wk

theorem unfoldStep (a b) : frames.Dev (ap (program a) (program b)) (box (stream b) a) := by
  have k : frames.use (output a) (program b) :=
    ⟨.self,body a,.inr (.inr ⟨_,rfl,body b⟩)⟩
  have e := Dev.beta k (Dev.refl _ _) (Dev.refl _ _)
  rw [inst,output,boxSub,show sub (push (program b) v) (wk a) = a from inst_wk _ _] at e
  exact e

def unrolled (a : Tm) : Nat → Tm
  | 0 => stream a
  | n+1 => box (unrolled a n) a

theorem unfoldNext (a n) : frames.Dev (unrolled a n) (unrolled a (n+1)) := by
  induction n with
  | zero => exact unfoldStep _ _
  | succ _ i =>
    exact .abs (.app (.app (.var _) (i.mapRen Nat.succ)) (.refl _ _))

theorem unfoldMany (C : Context) (a n) :
    frames.Path (C.atTerm (stream a)) (C.atTerm (unrolled a n)) := by
  apply C.path
  induction n with
  | zero => exact .nil _
  | succ n i => exact i.trans (unfoldNext a n).path

theorem compare (C : Context) (a n) (p : Red (C.atTerm (stream a)) x)
    (l : Approx x y) (r : Approx y (C.atTerm (unrolled a n))) : H x y := by
  have h := unfoldMany C a n
  exact (framesInterval h.red p l r (.inl h)).2

end Copies

end RangeH.Marks.Clock
