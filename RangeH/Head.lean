import RangeH.Beta
/- Head evaluation with a stack. An empty stack under a lambda opens its
   binder. Unused arguments are never evaluated. -/
namespace RangeH
open Tm

inductive Eval : Tm → List Tm → Prop where
  | var (i xs) : Eval (v i) xs
  | app {f a xs} : Eval f (a :: xs) → Eval (ap f a) xs
  | pop {b a xs} : Eval (inst b a) xs → Eval (lam b) (a :: xs)
  | under {b} : Eval b [] → Eval (lam b) []

abbrev Sol (t : Tm) := Eval t []

/-- A proof of parallel reduction with a budget for duplicating arguments.
The cost of using a variable is specified by the surrounding redexes. -/
def consCost (k : Nat) (e : Nat → Nat) : Nat → Nat
  | 0 => k
  | i+1 => e i

inductive Cost : (Nat → Nat) → Tm → Tm → Nat → Prop where
  | var {e} (i) : Cost e (v i) (v i) (e i)
  | app {e f g x y k m} : Cost e f g k → Cost e x y m → Cost e (ap f x) (ap g y) (k + m)
  | abs {e b c k} : Cost (consCost 0 e) b c k → Cost e (lam b) (lam c) k
  | beta {e b c x y k m} : Cost e x y k → Cost (consCost k e) b c m →
      Cost e (ap (lam b) x) (inst c y) (m+1)

theorem Par.cost {a b} (h : Par a b) (e : Nat → Nat) : ∃ n, Cost e a b n := by
  induction h generalizing e with
  | var i => exact ⟨_, .var i⟩
  | ap _ _ f x =>
    obtain ⟨_, p⟩ := f e
    obtain ⟨_, q⟩ := x e
    exact ⟨_, .app p q⟩
  | lam _ b =>
    obtain ⟨_, p⟩ := b (consCost 0 e)
    exact ⟨_, .abs p⟩
  | beta _ _ b x =>
    obtain ⟨k, q⟩ := x e
    obtain ⟨_, p⟩ := b (consCost k e)
    exact ⟨_, .beta q p⟩

theorem Cost.par {a b n e} (h : Cost e a b n) : Par a b := by
  induction h with
  | var i => exact .var i
  | app _ _ p q => exact .ap p q
  | abs _ p => exact .lam p
  | beta _ _ p q => exact .beta q p

theorem Cost.mapRen {a b n e} (h : Cost e a b n) (r : Nat → Nat) {d : Nat → Nat}
    (hr : ∀ i, d (r i) = e i) : Cost d (ren r a) (ren r b) n := by
  induction h generalizing r d with
  | var i => rw [← hr i]; exact .var _
  | app _ _ p q => exact .app (p r hr) (q r hr)
  | abs _ p =>
    apply Cost.abs
    apply p (inc r)
    intro i
    cases i with
    | zero => rfl
    | succ i => exact hr i
  | beta _ _ p q =>
    rw [ren_inst]
    refine .beta (p r hr) (q (inc r) ?_)
    intro i
    cases i with
    | zero => rfl
    | succ i => exact hr i

theorem Cost.lift {e d : Nat → Nat} {s r : Env}
    (hs : ∀ i, Cost d (s i) (r i) (e i)) (k : Nat) :
    ∀ i, Cost (consCost k d) (up s i) (up r i) (consCost k e i)
  | 0 => .var 0
  | i+1 => (hs i).mapRen Nat.succ (fun _ => rfl)

theorem Cost.mapSub {a b n e} (h : Cost e a b n) {s r : Env} {d : Nat → Nat}
    (hs : ∀ i, Cost d (s i) (r i) (e i)) : Cost d (sub s a) (sub r b) n := by
  induction h generalizing s r d with
  | var i => exact hs i
  | app _ _ p q => exact .app (p hs) (q hs)
  | abs _ p => exact .abs (p (Cost.lift hs 0))
  | beta _ _ p q =>
    rw [sub_inst]
    exact .beta (p hs) (q (Cost.lift hs _))

theorem Cost.pop {x y b c k m e} (p : Cost e x y k) (q : Cost (consCost k e) b c m) :
    Cost e (inst b x) (inst c y) m := by
  apply q.mapSub
  intro i
  cases i with
  | zero => exact p
  | succ i => exact .var i

inductive Stack (R : Tm → Tm → Prop) : List Tm → List Tm → Prop where
  | nil : Stack R [] []
  | cons {x y xs ys} : R x y → Stack R xs ys → Stack R (x :: xs) (y :: ys)

def freeCost : Nat → Nat := fun _ => 0

inductive Outer : Tm → Tm → Prop where
  | var (i) : Outer (v i) (v i)
  | app {f g x y} : Par f g → Par x y → Outer (ap f x) (ap g y)
  | abs {b c} : Par b c → Outer (lam b) (lam c)

theorem Cost.expose {a b xs n} (p : Cost freeCost a b n)
    (k : ∀ t, Outer t b → Eval t xs) : Eval a xs := by
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    cases p with
    | var i => exact k _ (.var i)
    | app h g => exact k _ (.app h.par g.par)
    | abs h => exact k _ (.abs h.par)
    | beta h g => exact .app (.pop (ih _ (Nat.lt_succ_self _) (Cost.pop h g) k))

theorem Eval.expand {b ys} (h : Eval b ys) {a xs} (p : Par a b)
    (q : Stack Par xs ys) : Eval a xs := by
  induction h generalizing a xs with
  | var i ys =>
    obtain ⟨_, hp⟩ := p.cost freeCost
    apply hp.expose
    intro t ht
    cases ht
    exact .var _ _
  | app _ ih =>
    obtain ⟨_, hp⟩ := p.cost freeCost
    apply hp.expose
    intro t ht
    cases ht with
    | app h k => exact .app (ih h (.cons k q))
  | pop _ ih =>
    obtain ⟨_, hp⟩ := p.cost freeCost
    apply hp.expose
    intro t ht
    cases ht with
    | abs h =>
      cases q with
      | cons hx ht =>
        obtain ⟨k,hk⟩ := hx.cost freeCost
        obtain ⟨_,hb⟩ := h.cost (consCost k freeCost)
        exact .pop (ih (Cost.pop hk hb).par ht)
  | under _ ih =>
    obtain ⟨_, hp⟩ := p.cost freeCost
    apply hp.expose
    intro t ht
    cases ht with
    | abs h =>
      cases q
      exact .under (ih h .nil)

/-- Reflect head convergence through any substitution and any extra stack. -/
theorem Eval.pull {t xs} (h : Eval t xs) {u : Tm} {s : Env} {ys zs}
    (ht : t = sub s u) (hx : xs = ys.map (sub s) ++ zs) : Eval u ys := by
  induction h generalizing u s ys zs with
  | var =>
    cases u with
    | v => exact .var _ _
    | ap | lam => simp [sub] at ht
  | @app f a xs h ih =>
    cases u with
    | v => exact .var _ _
    | lam => simp [sub] at ht
    | ap g b =>
      simp only [sub, Tm.ap.injEq] at ht
      exact .app (ih (s := s) (zs := zs) ht.1 (by simp [hx,ht.2]))
  | @pop b a xs h ih =>
    cases u with
    | v => exact .var _ _
    | ap => simp [sub] at ht
    | lam c =>
      simp only [sub,Tm.lam.injEq] at ht
      subst b
      cases ys with
      | nil =>
        apply Eval.under
        exact ih (s := push a s) (zs := xs) (inst_up _ _ _) rfl
      | cons d ds =>
        simp only [List.map_cons,List.cons_append,List.cons.injEq] at hx
        apply Eval.pop
        exact ih (s := s) (zs := zs) (by rw [sub_inst,hx.1]) hx.2
  | under _ ih =>
    cases u with
    | v => exact .var _ _
    | ap => simp [sub] at ht
    | lam b =>
      simp only [sub,Tm.lam.injEq] at ht
      cases ys with
      | cons => simp at hx
      | nil => exact .under (ih (s := up s) (zs := []) ht rfl)

theorem Eval.sol {t xs} (h : Eval t xs) : Sol t :=
  h.pull (s := v) (zs := xs) (sub_id t).symm rfl

theorem Sol.pull {s t} (h : Sol (sub s t)) : Sol t :=
  Eval.pull h (s := s) (zs := []) rfl rfl

theorem Sol.back {a b} (h : Sol b) (r : Red a b) : Sol a := by
  induction r with
  | refl => exact h
  | step p _ ih => exact Eval.expand (ih h) p .nil

def spine (t : Tm) (xs : List Tm) : Tm := xs.foldl ap t
@[simp] theorem spine_nil (t) : spine t [] = t := rfl
@[simp] theorem spine_cons (t x xs) : spine t (x::xs) = spine (ap t x) xs := rfl

theorem Red.spineArg {a b} (r : Red a b) (xs) : Red (spine a xs) (spine b xs) := by
  induction xs generalizing a b with
  | nil => exact r
  | cons x xs ih => exact ih (r.ap (.refl x))

inductive Neutral : Tm → Prop where
  | var (i) : Neutral (v i)
  | app {f x} : Neutral f → Neutral (ap f x)

inductive Hnf : Tm → Prop where
  | neu {t} : Neutral t → Hnf t
  | abs {b} : Hnf b → Hnf (lam b)

theorem Neutral.more {t} (h : Neutral t) (xs) : Neutral (spine t xs) := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih => exact ih (.app h)

theorem Eval.hnf {t xs} (h : Eval t xs) : ∃ u, Red (spine t xs) u ∧ Hnf u := by
  induction h with
  | var i xs => exact ⟨_,.refl _,.neu ((Neutral.var i).more xs)⟩
  | app _ ih => exact ih
  | @pop b a xs _ ih =>
    obtain ⟨u,r,k⟩ := ih
    exact ⟨u,((Red.beta b a).spineArg xs).trans r,k⟩
  | under _ ih =>
    obtain ⟨u,r,k⟩ := ih
    exact ⟨_,r.lam,.abs k⟩

theorem Neutral.eval {t} (h : Neutral t) (xs) : Eval t xs := by
  induction h generalizing xs with
  | var => exact .var _ _
  | app _ ih => exact .app (ih _)

theorem Hnf.sol {t} (h : Hnf t) : Sol t := by
  induction h with
  | neu n => exact n.eval []
  | abs _ ih => exact .under ih

theorem sol_iff_hnf {t} : Sol t ↔ ∃ u, Red t u ∧ Hnf u :=
  ⟨fun h => Eval.hnf h,fun ⟨_,r,k⟩ => k.sol.back r⟩

theorem Neutral.par {a b} (h : Neutral a) (p : Par a b) : Neutral b := by
  induction p with
  | var => exact h
  | ap _ _ ih _ => cases h with | app k => exact .app (ih k)
  | lam => cases h
  | beta => cases h with | app k => cases k

theorem Hnf.par {a b} (h : Hnf a) (p : Par a b) : Hnf b := by
  induction h generalizing b with
  | neu k => exact .neu (k.par p)
  | abs _ ih => cases p with | lam p => exact .abs (ih p)

theorem Hnf.red {a b} (h : Hnf a) (r : Red a b) : Hnf b := by
  induction r with
  | refl => exact h
  | step p _ ih => exact ih (h.par p)

theorem Sol.fwd {a b} (h : Sol a) (r : Red a b) : Sol b := by
  obtain ⟨_,k,n⟩ := sol_iff_hnf.mp h
  obtain ⟨_,s,u⟩ := r.join k
  exact (n.red u).sol.back s

theorem sol_ident : Sol ident := .under (.var 0 [])

theorem Eval.avoidsBot {t xs} (h : Eval t xs) :
    t ≠ bot ∧ (t = delta → ∀ ys, xs ≠ delta :: ys) := by
  induction h with
  | var => simp [bot,delta]
  | app _ ih =>
    constructor
    · intro eq
      simp only [bot,Tm.ap.injEq] at eq
      exact ih.2 eq.1 _ (by rw [eq.2])
    · simp [delta]
  | pop _ ih =>
    refine ⟨by simp [bot], ?_⟩
    intro eq ys he
    simp only [delta,Tm.lam.injEq] at eq
    simp only [List.cons.injEq] at he
    apply ih.1
    rw [eq,he.1]
    rfl
  | under => simp [bot]

theorem not_sol_bot : ¬Sol bot := fun h => (Eval.avoidsBot h).1 rfl

end RangeH
