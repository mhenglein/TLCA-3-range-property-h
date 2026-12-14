import extension.OffsetExample

/- An unused binder lets a root step count as two descents.
   Descending under it changes the numbering of free variables.
   Allow arbitrary renaming and raising of the label at the root
   after any descent. -/
namespace RangeH.Marks.Clock
open L Frontier

namespace Events

variable {m : Nat} {x y a b f g : L} {p q r : Rank} {c : Mode}

def Skip (m : Nat) (y x : L) :=
  ∃ z s q, Move m z x ∧ y = rise q (liftL s z)

theorem Skip.direct (e : Move m y x) : Skip m y x :=
  ⟨_,id,zero,e,by rw [liftId,riseZero]⟩

private theorem inverse (h : Move m y (rise p (liftL s x))) :
    ∃ z t q, Move m z x ∧ y = rise q (liftL t z) := by
  have step {r} (e : Head (rise p (liftL s x)) r y) (l : height r < m) :
      Skip m y x := by
    obtain ⟨_,k,rfl⟩ := e.riseInv
    obtain ⟨_,d,rfl⟩ := k.liftInv
    exact ⟨_,_,_,.head d l,rfl⟩
  cases x with
  | v => cases h with | head e l => exact step e l
  | lam =>
    cases h with
    | under => exact ⟨_,inc s,zero,.under ..,(riseZero _).symm⟩
    | head e l => exact step e l
  | ap =>
    cases h with
    | left => exact ⟨_,s,zero,.left ..,(riseZero _).symm⟩
    | right => exact ⟨_,s,zero,.right ..,(riseZero _).symm⟩
    | head e l => exact step e l

theorem skipAccessible (m : Nat) (x : L) : Acc (Skip m) x := by
  suffices h : ∀ s p, Acc (Skip m) (rise p (liftL s x)) by
    simpa only [riseZero,liftId] using h id zero
  have w := safeAll m x
  induction w with
  | intro x _ ih =>
    intro s p
    constructor
    rintro _ ⟨_,t,q,e,rfl⟩
    obtain ⟨_,_,_,d,rfl⟩ := inverse e
    rw [liftRise,riseRise,liftLift]
    exact ih _ d _ _

private theorem liftSame (b : L) (s t) (e : ren s b.raw = ren t b.raw) :
    liftL s b = liftL t b := by
  induction b generalizing s t with
  | v => simp only [L.raw,ren,Tm.v.injEq] at e; rw [liftL,liftL,e]
  | ap _ _ _ i j =>
    simp only [L.raw,ren,Tm.ap.injEq] at e
    rw [liftL,liftL,i _ _ e.1,j _ _ e.2]
  | lam _ _ _ i =>
    simp only [L.raw,ren,Tm.lam.injEq] at e
    rw [liftL,liftL,i _ _ e]

private theorem unused {t : Tm} (e : b.raw = wk t) (a : L) :
    plug b a = liftL Nat.pred b := by
  have d : liftL Nat.succ (liftL Nat.pred b) = b := by
    rw [liftLift,← liftId b] -- both occurrences
    rw [liftLift]
    apply liftSame
    simp only [e,wk,ren_ren]
    rfl
  unfold plug
  conv => lhs; rw [← d,fillLift]
  exact fillId _

theorem Skip.discard {t : Tm} (e : b.raw = wk t) :
    Relation.TransGen (Skip m) (fire p r c b a) (ap p (lam r c b) a) := by
  rw [fire,unused e]
  exact .tail (.single ⟨_,_,_,.under ..,rfl⟩) (.direct (.left ..))

theorem skipHops (w : Relation.TransGen (Hop m) y x) :
    Relation.TransGen (Skip m) y x := by
  have h {t u} : Hop m t u → Skip m t u := by
    rintro ⟨_,_,d,rfl⟩
    exact ⟨_,id,_,d,by rw [liftId]⟩
  induction w with
  | single e => exact .single (h e)
  | tail _ e i => exact .tail i (h e)

end Events

end RangeH.Marks.Clock
