import extension.DemandRows

/- Mask one capture-free occurrence with a new free variable.
   A genuine return of the bare variable allows us to bypass
   the whole prefix, including calls which require their input. -/
namespace RangeH.Marks.Clock
open Frontier

namespace Hole

def liftBy : Nat → Nat → Nat
  | 0 => id
  | n+1 => fun i => (liftBy n i)+1

def downBy : Nat → Nat → Nat
  | 0 => id
  | n+1 => fun i => downBy n i.pred

def insert : Nat → Nat → Nat
  | 0 => Nat.succ
  | n+1 => inc (insert n)

theorem reverseLift (n i) : downBy n (liftBy n i) = i := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

inductive Mask (a : Tm) : Nat → Tm → Tm → Prop where
  | here (i) : Mask a i (ren (liftBy i) a) (.v i)
  | left {i x y} : Mask a i x y → (t : Tm) →
      Mask a i (.ap x t) (.ap y (ren (insert i) t))
  | right {i x y} : (t : Tm) → Mask a i x y →
      Mask a i (.ap t x) (.ap (ren (insert i) t) y)
  | abs {i x y} : Mask a (i+1) x y → Mask a i (.lam x) (.lam y)

def Returns (x : Tm) := ∃ a y, Mask a 0 x y ∧ y ≠ .v 0 ∧ Red y (.v 0)

open L Events

variable {i m : Nat} {a x y : Tm} {t z u v : L} {s : MapL}

/-- Renaming away a binder can change syntax in an unsolvable piece
    of a pruning. All labels outside such pieces remain the same. -/
theorem renamePruning {r} (e : Approx z.raw x) (h : ren r x = x) :
    Link Eq (liftL r z) z ∧ Twin (liftL r z).raw z.raw := by
  have erased {z : L} {r} (w : ¬ Sol z.raw) :
      Link Eq (liftL r z) z ∧ Twin (liftL r z).raw z.raw := by
    have j : ¬ Sol (liftL r z).raw := by rw [rawLift]; exact fun s => w (Sol.pullRen s)
    exact ⟨.erase j,.erase j (fun _ => w)⟩
  induction z generalizing x r with
  | v =>
    cases e with
    | erase w => exact erased w
    | var => simp only [ren,Tm.v.injEq] at h; rw [liftL,h]; exact ⟨identical _,.refl _ _⟩
  | lam _ c _ ih =>
    cases e with
    | erase w => exact erased w
    | abs e =>
      obtain ⟨w,d⟩ := ih e (Tm.lam.inj h)
      exact ⟨.abs ⟨rfl,by rintro _ _ rfl; rfl⟩ w,.abs d⟩
  | ap _ _ _ ih ik =>
    cases e with
    | erase w => exact erased w
    | app e f =>
      obtain ⟨w,d⟩ := ih e (Tm.ap.inj h).1
      obtain ⟨u,v⟩ := ik f (Tm.ap.inj h).2
      exact ⟨.app rfl w u,.app d v⟩

def EnvAt (i : Nat) (u : L) (s : MapL) :=
  (∀ k, s (insert i k) = fresh k) ∧ s i = liftL (liftBy i) u

theorem EnvAt.under (e : EnvAt i u s) : EnvAt (i+1) u (shiftL s) := by
  constructor
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      change liftL Nat.succ (s (insert i k)) = _
      rw [e.1]
      rfl
  change liftL Nat.succ (s i) = _
  rw [e.2,liftLift]
  rfl

theorem EnvAt.fixed (e : EnvAt i u s) (t) : fill s (liftL (insert i) t) = t := by
  rw [fillLift,show (fun k => s (insert i k)) = fresh from funext e.1,fillId]

def Located (m i : Nat) (y : Tm) (v t : L) :=
  (y = .v i ∧ ∃ g, v = liftL g t) ∨ ∀ p, Relation.TransGen (Skip m) (rise p v) t

theorem Located.down {j w} (l : Located m i y v t) (e : Move m t z) :
    Located m j w v z := by
  right
  intro p
  rcases l with ⟨_,g,rfl⟩|h
  · exact .single ⟨_,_,_,e,rfl⟩
  exact .tail (h p) (.direct e)

/-- A mask in an enlargement induces a test on a pruning.
    An erased ancestor of the hole makes the test independent
    of the input. Use bottom for that case. -/
def Test (m i : Nat) (y : Tm) (z t : L) :=
  ∃ d u v, Approx d.raw y ∧ Link Eq u v ∧ (Sol u.raw → Located m i y v t) ∧
    ∀ s, EnvAt i u s → Link Eq (fill s d) z ∧ Twin (fill s d).raw z.raw

theorem missing (w : ¬ Sol z.raw) : Test m i y z t := by
  refine ⟨liftL (insert i) z,mark bot,_,?_,identical _,fun j => ?_,?_⟩
  · rw [rawLift]
    exact .erase (fun q => w (Sol.pullRen q)) (by simp)
  · rw [rawMark] at j
    exact (not_sol_bot j).elim
  intro s e
  rw [e.fixed]
  exact ⟨identical _,.refl _ _⟩


theorem Mask.test (h : Mask a i x y) (e : Approx z.raw x) (l : Link Eq z t) :
    Test m i y z t := by
  induction h generalizing z t with
  | here i =>
    refine ⟨fresh i,liftL (downBy i) z,liftL (downBy i) t,.var _,l.lift _,
      fun _ => .inl ⟨rfl,_,rfl⟩,?_⟩
    intro s k
    change Link Eq (rise zero (s i)) z ∧ Twin (rise zero (s i)).raw z.raw
    rw [riseZero,k.2,liftLift]
    apply renamePruning e
    rw [ren_ren]
    simp only [reverseLift]
  | @abs i x y _ ih =>
    cases l with
    | erase k => exact missing k
    | var | app => cases e with | erase k => exact missing k
    | @abs p _ c _ _ _ k =>
      cases e with
      | erase k => exact missing k
      | abs e =>
        obtain ⟨d,u,v,w,h,f,j⟩ := ih e k
        refine ⟨lam p c d,u,v,.abs w,h,fun live => (f live).down (.under ..),?_⟩
        intro s q
        obtain ⟨p,r⟩ := j _ q.under
        exact ⟨.abs ⟨rfl,by rintro _ _ rfl; rfl⟩ p,.abs r⟩
  | @left i x y _ b ih =>
    cases l with
    | erase k => exact missing k
    | var | abs => cases e with | erase k => exact missing k
    | @app p _ _ _ a _ _ k _ =>
      cases e with
      | erase k => exact missing k
      | app e f =>
        obtain ⟨d,u,v,w,h,g,j⟩ := ih e k
        refine ⟨ap p d (liftL (insert i) a),u,v,.app w (by rw [rawLift]; exact f.mapRen _),
          h,fun live => (g live).down (.left ..),?_⟩
        intro s q
        obtain ⟨p,r⟩ := j _ q
        rw [fill,q.fixed]
        exact ⟨.app rfl p (identical _),.app r (.refl _ _)⟩
  | @right i x y b _ ih =>
    cases l with
    | erase k => exact missing k
    | var | abs => cases e with | erase k => exact missing k
    | @app p _ a _ _ _ _ _ k =>
      cases e with
      | erase k => exact missing k
      | app f e =>
        obtain ⟨d,u,v,w,h,g,j⟩ := ih e k
        refine ⟨ap p (liftL (insert i) a) d,u,v,.app (by rw [rawLift]; exact f.mapRen _) w,
          h,fun live => (g live).down (.right ..),?_⟩
        intro s q
        obtain ⟨p,r⟩ := j _ q
        rw [fill,q.fixed]
        exact ⟨.app rfl (identical _) p,.app (.refl _ _) r⟩

end Hole

end RangeH.Marks.Clock
