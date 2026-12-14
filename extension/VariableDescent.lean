import extension.ArgumentRoute

/- A variable may change name and acquire a higher rank. Such a
   substitution creates no head step and preserves the rank of
   every head step it transports. -/
namespace RangeH.Marks.Clock.Events
open L

variable {m : Nat} {x y : L} {p r : Rank} {s : MapL}

def Flex (m : Nat) (y x : L) :=
  ∃ z p, ∃ s : MapL, Move m z x ∧ (∀ i, ∃ r j, s i = v r j) ∧ y = rise p (fill s z)

theorem Skip.flex (h : Skip m y x) : Flex m y x := by
  obtain ⟨z,t,q,e,rfl⟩ := h
  have d := fillLift z fresh t
  rw [fillId] at d
  exact ⟨z,q,_,e,fun _ => ⟨_,_,rfl⟩,congrArg (rise q) d⟩

theorem Flex.body {p r q : Rank} {c : Mode} {b : L} :
    Flex m (rise p (fill (consL (v r 0) (fun i => fresh (i+1))) b)) (lam q c b) := by
  refine ⟨_,p,_,.under ..,?_,rfl⟩
  intro i
  cases i <;> exact ⟨_,_,rfl⟩

private theorem headBefore (vars : ∀ i, ∃ r j, s i = v r j)
    (e : Head (fill s x) r y) : ∃ z, Head x r z ∧ y = fill s z := by
  induction x generalizing y with
  | v p i =>
    obtain ⟨_,_,h⟩ := vars i
    rw [fill,h] at e
    cases e
  | lam => cases e
  | ap p f a ih =>
    cases f with
    | v q i =>
      obtain ⟨_,_,h⟩ := vars i
      rw [fill,fill,h] at e
      cases e with | left k => cases k
    | lam =>
      cases e with
      | beta => exact ⟨_,.beta ..,(fillFire _ _ _ _ _ _).symm⟩
      | left k => cases k
    | ap =>
      cases e with
      | left k =>
        obtain ⟨_,g,rfl⟩ := ih k
        exact ⟨_,.left g,rfl⟩

private theorem moveBefore (vars : ∀ i, ∃ r j, s i = v r j)
    (e : Move m y (rise p (fill s x))) : Flex m y x := by
  have step {r} (h : Head (rise p (fill s x)) r y) (l : height r < m) : Flex m y x := by
    obtain ⟨_,k,rfl⟩ := h.riseInv
    obtain ⟨_,d,rfl⟩ := headBefore vars k
    exact ⟨_,p,s,.head d l,vars,rfl⟩
  cases x with
  | v q i =>
    obtain ⟨_,_,h⟩ := vars i
    rw [fill,h] at e
    cases e with | head k => cases k
  | ap =>
    cases e with
    | left => exact ⟨_,zero,s,.left ..,vars,(riseZero _).symm⟩
    | right => exact ⟨_,zero,s,.right ..,vars,(riseZero _).symm⟩
    | head k l => exact step k l
  | lam =>
    cases e with
    | under =>
      refine ⟨_,zero,shiftL s,.under ..,?_,(riseZero _).symm⟩
      intro i
      cases i with
      | zero => exact ⟨_,_,rfl⟩
      | succ i =>
        obtain ⟨_,_,h⟩ := vars i
        rw [shiftL,consL,h]
        exact ⟨_,_,rfl⟩
    | head k l => exact step k l

theorem flexAccessible (m : Nat) (x : L) : Acc (Flex m) x := by
  suffices h : ∀ (s : MapL) p, (∀ i, ∃ r j, s i = v r j) →
      Acc (Flex m) (rise p (fill s x)) by
    simpa only [riseZero,fillId] using h fresh zero (fun _ => ⟨_,_,rfl⟩)
  have w := safeAll m x
  induction w with
  | intro x _ ih =>
    intro s p vars
    constructor
    rintro _ ⟨_,q,t,e,b,rfl⟩
    obtain ⟨_,_,_,d,a,rfl⟩ := moveBefore vars e
    rw [fillRise,riseRise,fillFill]
    refine ih _ d _ _ ?_
    intro i
    obtain ⟨_,j,h⟩ := a i
    obtain ⟨_,_,k⟩ := b j
    rw [h,fill,k]
    exact ⟨_,_,rfl⟩

end RangeH.Marks.Clock.Events
