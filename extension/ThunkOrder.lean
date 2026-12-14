import extension.ThunkHead

/- Recover the raw constructors at live positions. A variable,
   a delayed elimination and an ordinary application respectively
   have a variable, a lambda and an application on the left. -/
namespace RangeH.Marks.Thunk
open Tm Frontier

variable {k : Bool} {a b t u x y f g z : Tm}

theorem delayShape (p : Shape k t u) : Shape k (delay t) (delay u) :=
  .abs (p.mapRen _)

theorem shape (a) (e : Shape k x y) : Shape k (encode a x) (encode a y) := by
  induction e with
  | var => exact .refl _ _
  | abs _ i => exact .abs (delayShape i)
  | app _ _ i j => exact .app (.app i (delayShape j)) (.refl _ _)
  | erase d h =>
    exact .erase (fun s => d ((represent a _).live.mp s))
      (fun l s => h l ((represent a _).live.mp s))

theorem undelay (p : Shape k (delay t) (delay u)) : Shape k t u := by
  cases p with
  | erase d h => exact .erase (fun s => d (delayLive.mpr s)) (fun l s => h l (delayLive.mpr s))
  | abs p =>
    have e := p.plug (.refl k ident)
    rwa [inst_wk,inst_wk] at e

private theorem rightDead (e : Shape k t u) (d : ¬ Sol t) (h : k = true) : ¬ Sol u := by
  subst k
  exact fun s => d ((Twin.flip e).sol s)

theorem Rep.reflect (p : Rep t x) (q : Rep u y) (e : Shape k t u) : Shape k x y := by
  have dead {x t u y} (p : Rep t x) (q : Rep u y) (e : Shape k t u) (d : ¬ Sol t) :
      Shape k x y :=
    .erase (fun s => d (p.live.mpr s)) (fun h s => rightDead e d h (q.live.mpr s))
  induction p generalizing u y with
  | var =>
    cases e with
    | erase d => exact (d (.app (.var _ _))).elim
    | app l =>
      cases l with
      | erase d => exact (d (.var _ _)).elim
      | var => cases q <;> exact .var _
  | abs p i =>
    cases e with
    | erase d h => exact dead (.abs p) q (.erase d h) d
    | abs l => cases q with | abs q => exact .abs (i q (undelay l))
  | @app t x w z a p r i j =>
    by_cases s : Sol (ap (ap t (delay w)) a)
    · cases e with
      | erase d => exact (d s).elim
      | app l =>
        cases l with
        | erase d => exact (d s.left).elim
        | app l d =>
          cases q with | app _ q b =>
          exact .app (i q l) (j b (undelay d))
    exact dead (.app _ p r) q e s
  | @hold t x a p i =>
    by_cases s : Sol (wrap a t)
    · cases e with
      | erase d => exact (d s).elim
      | app l =>
        cases l with
        | erase d => exact (d s.left).elim
        | abs l => cases q with | hold _ q => exact i q (undelay (.abs l))
    exact dead (.hold _ p) q e s

theorem shapeIff : Shape k (encode a x) (encode a y) ↔ Shape k x y :=
  ⟨(represent _ _).reflect (represent _ _),shape _⟩

end RangeH.Marks.Thunk
