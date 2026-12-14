import extension.MarkerCriterion

/- A live instance of the operator test with proper enlargement
   twice and no initial comparison of the cores. The surrounding
   operator really discards the discrepant data. -/
namespace RangeH.Marks.Thunk
open Tm Frontier Guard Clock Clock.Rule
namespace Sample

def payload (a : Tm) := ap (ap (v 0) (delay a)) ident
def ignore (t : Tm) := ap (delay (delay ident)) (delay t)
def point (a : Tm) := ignore (payload a)

variable {a b t u : Tm} {k : Bool}

private theorem discardArg (x y) : returns.Path (ap (delay (lam x)) y) (lam x) := by
  have h : returns.use (wk (lam x)) y := ⟨_,rfl⟩
  have e := (Dev.beta h (.refl _ _) (.refl _ _)).path
  rw [inst_wk] at e
  exact e

theorem run (t) : returns.Path (ap (ignore t) ident) ident :=
  ((discardArg _ _).app (.nil _)).trans (discardArg _ _)

theorem ahead (t u) : Ahead (ignore t) (ignore u) := by
  let v := ap (ignore t) ident
  refine ⟨ap (delay (delay v)) (delay u),0,discardArg _ _,?_⟩
  exact ((run t).wk.abs.wk.abs).app (.nil _)

theorem live (a) : Sol (payload a) := .app (.app (.var _ _))

theorem reflect (p : Shape k (ignore t) (ignore u)) : Shape k t u := by
  cases p with
  | erase e => exact (e (sol_ident.back (run _).red).left).elim
  | app _ h => exact undelay h

theorem shapeIff : Shape k (point a) (point b) ↔ Shape k a b := by
  constructor
  · intro h
    cases reflect h with
    | erase e => exact (e (live _)).elim
    | app l =>
      cases l with
      | erase e => exact (e (live _).left).elim
      | app _ r => exact undelay r
  exact fun h => .app (.refl _ _) (delayShape
    (.app (.app (.var _) (delayShape h)) (.refl _ _)))

theorem apart (a b) :
    ¬ Approx (ignore (wrap ident (payload a))) (point b) ∧
    ¬ Approx (point b) (ignore (wrap ident (payload a))) := by
  have s := (live a).back (release ident _)
  constructor
  · intro h
    cases reflect h with
    | erase e => exact e s
    | app l => cases l with | erase e => exact e s.left
  intro h
  cases reflect h with
  | erase e => exact e (live _)
  | app l => cases l with | erase e => exact e (live _).left

theorem site (a b) : Site (point a) (point b) := by
  have c : Closed ident := Nat.zero_lt_succ _
  have t : Trim ident (wrap ident (payload a)) (payload a) := .drop (.refl _ _)
  exact ⟨⟨_,_,rfl⟩,⟨_,_,rfl⟩,sol_ident.back (run _).red,_,_,.inl (ahead _ _),
    .app (.refl _ _) (t.map c),.refl _ _,apart a b⟩

theorem proper :
    ∃ g y h, Site g h ∧ Approx g y ∧ Approx y h ∧ ¬ Twin g y ∧ ¬ Twin y h ∧
      H (ap g ident) (ap y ident) := by
  have botLe (t) : Approx bot t := .erase not_sol_bot (by simp)
  refine ⟨point bot,point (ap (v 0) bot),point (ap (v 0) ident),site _ _,
    shapeIff.mpr (botLe _),shapeIff.mpr (.app (.var _) (botLe _)),?_,?_,
    (run _).red.eqH.trans (run _).red.eqH.symm⟩
  · exact fun h => not_sol_bot ((Twin.flip (shapeIff.mp h)).sol (.app (.var _ _)))
  intro h
  cases shapeIff.mp h with
  | erase e => exact e (.app (.var _ _))
  | app _ r => exact not_sol_bot ((Twin.flip r).sol sol_ident)

end Sample

end RangeH.Marks.Thunk
