import extension.GrowthAgreement

/- The original and encoded clocks differ by at most one pass.
   Any two lambda representatives of the same raw term have
   literally the same complete development. -/
namespace RangeH.Marks.Wrap
open Tm Frontier

variable {x y z t u b a f g : Tm} {n : Nat} {k : Bool}

theorem unbox (h : Boxed t) : pass (eta t) = pass t := by
  obtain ⟨b,rfl⟩ := h
  exact passLam _

private theorem passOp (e : pass (eta t) = pass (eta u)) (h : pass a = pass b) :
    pass (ap t a) = pass (ap u b) := by
  rw [← passApply t,← passApply u]
  have eq := lam.inj e
  change inst (Par.complete _) (pass a) = inst (Par.complete _) (pass b)
  rw [eq,h]

theorem canonical (d : Rep t x) : pass (eta t) = pass (encode x) := by
  induction d with
  | var => rfl
  | tag _ i => exact (passLam _).trans i
  | abs w _ i =>
    rw [unbox w] at i
    rw [encode,passLam,passLam]
    exact congrArg lam i
  | app _ w _ i j =>
    rw [unbox w] at j
    rw [encode,passOther (by rintro ⟨_,e⟩; cases e),passOther (by rintro ⟨_,e⟩; cases e)]
    exact congrArg eta (passOp (i.trans (unbox (boxed _)).symm) j)

theorem canonicalBox (w : Boxed t) (d : Rep t x) : pass t = pass (encode x) :=
  (unbox w).symm.trans (canonical d)

theorem Boxed.passes (e : Boxed t) (n) : Boxed (RangeH.passes n t) := by
  induction n generalizing t with
  | zero => exact e
  | succ _ i => exact i e.pass

theorem stage (x n) : passes (n+1) (encode x) = pass (encode (passes n x)) := by
  rw [Nat.add_comm,passesSum]
  exact canonicalBox ((boxed x).passes n) ((representing x).passes n)

theorem recover (p : Shape k (passes n (encode x)) (passes n (encode y))) :
    Shape k (passes n x) (passes n y) :=
  ((representing _).passes n).reflect ((representing _).passes n) p

theorem advance (p : Shape k (passes n x) (passes n y)) :
    Shape k (passes (n+1) (encode x)) (passes (n+1) (encode y)) := by
  rw [stage,stage]
  cases k with
  | false => exact passesApprox (shape p) 1
  | true => exact twinPasses (shape p) 1

theorem synchronize : Sync (encode x) (encode y) ↔ Sync x y := by
  constructor
  · rintro ⟨n,p⟩; exact ⟨n,recover p⟩
  rintro ⟨n,p⟩; exact ⟨n+1,advance p⟩

/-- The extra pass in advance is necessary, even on closed terms. -/
theorem lag :
    let y := lam (ap ident (v 0))
    Closed ident ∧ Closed y ∧ pass ident = pass y ∧
    (¬ Approx (pass (encode ident)) (pass (encode y))) ∧
    passes 2 (encode ident) = passes 2 (encode y) := by
  refine ⟨Nat.zero_lt_succ _,⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩,rfl,?_,rfl⟩
  change ¬ Approx (lam (eta (v 0))) (lam (eta (eta (eta (v 0)))))
  intro h
  cases h with
  | erase e => exact e (.under (etaSol (.var _ _)))
  | abs h =>
    cases h with
    | erase e => exact e (etaSol (.var _ _))
    | abs h =>
      cases h with
      | erase e => exact e (.app (.var _ _))
      | app l => cases l with | erase e => exact e (.var _ _)

/-- On a structurally ordered pair there is no delay. -/
theorem Rep.align (p : Rep t x) (q : Rep u y) (l : Approx t u) (h : Twin x y) : Twin t u := by
  have dead {t u x y} (p : Rep t x) (q : Rep u y) (h : Twin x y) (d : ¬ Sol t) : Twin t u :=
    .erase d (fun _ a => d (p.expansion.live.mpr (h.flip.sol (q.expansion.live.mp a))))
  induction p generalizing u y with
  | var =>
    cases l with
    | var => exact .var _
    | erase d => exact (d (.var _ _)).elim
  | app a w b i j =>
    have z := dead (.app a w b) q h
    cases l with
    | erase d => exact z d
    | app l r =>
      cases q with | app q _ k =>
      cases h with
      | erase d => exact z fun s => d ((Rep.app a w b).expansion.live.mp s)
      | app h e => exact .app (i q l h) (j k r e)
  | abs w a i =>
    have z := dead (.abs w a) q h
    cases l with
    | erase d => exact z d
    | abs l =>
      cases q with
      | tag =>
        obtain ⟨_,rfl⟩ := w
        cases l with | erase d =>
        exact z fun s => by cases s; exact d (by assumption)
      | abs _ q =>
        cases h with
        | erase d => exact z fun s => d ((Rep.abs w a).expansion.live.mp s)
        | abs h => exact .abs (i q l h)
  | tag a i =>
    have z := dead (.tag a) q h
    cases l with
    | erase d => exact z d
    | abs l =>
      cases q with
      | tag q => exact .abs (.app ((i q (tagInv (.abs l)) h).mapRen _) (.var _))
      | abs w =>
        obtain ⟨_,rfl⟩ := w
        cases l with | erase d =>
        exact z fun s => by cases s; exact d (by assumption)

theorem aligned (l : Approx x y) (n) :
    Twin (passes n (encode x)) (passes n (encode y)) ↔ Twin (passes n x) (passes n y) :=
  ⟨recover,((representing _).passes n).align ((representing _).passes n)
    (passesApprox (shape l) n)⟩

end RangeH.Marks.Wrap
