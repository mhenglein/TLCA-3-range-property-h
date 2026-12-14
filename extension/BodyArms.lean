import extension.BodyRoute
import extension.LaterShift

/- The two operators are already abstractions. Only the shifted
   arm calls for extra events in the body. -/
namespace RangeH.Marks.Clock
open Frontier L
namespace Events

variable {x y a b f g u v : L} {i j n d : Nat} {p q r t : Rank} {c e : Mode}
  {rs : List Rank}

def LaterBody (n : Nat) (x a : L) :=
  ∀ ⦃p r c f u⦄, x = ap p (lam r c f) u → ∃ q g v w, a = ap q g v ∧ Flow n (rise w u) v ∧
    ∀ ⦃s e t⦄, g = lam s e t → ∃ z l, Route n (Adjust z l f) (Adjust z l t)

theorem laterBody (h : Run x rs) (pos : i ≤ rs.length) (le : i < j)
    (w : Unshared (j-i) (state x i).raw) (e : Split n (state x j) a) :
    LaterBody n (state x i) a := by
  intro p r c f u eq
  obtain ⟨_,v,_⟩ := tail h pos
  have z : state x j = state (state x i) (j-i) := by rw [← add,Nat.add_sub_of_le (by omega)]
  rw [z,eq] at e
  rw [eq] at w v
  generalize diff : j-i = k at e w
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨_,_,_,d⟩ := forwardsAt v w.forwards
    obtain ⟨_,_,rfl,l,g⟩ := e.2 d
    refine ⟨_,_,_,_,rfl,g,?_⟩
    rintro _ _ _ rfl
    exact bodyRoute v w d l

def Arms (n : Nat) (x y a b : L) :=
  (LaterBody n x a ∧ Split n y b) ∨ (Split n x a ∧ LaterBody n y b)

theorem Arms.align (h : Arms n (ap p (lam r c f) x) (ap q (lam t e g) y) a b)
    (rel : Link (Spread d) b a) (sb : Sol b.raw) :
    ∃ pa ra ca i u pb rb cb j v z l w k,
      a = ap pa (lam ra ca i) u ∧ b = ap pb (lam rb cb j) v ∧
      Flow n (rise z x) u ∧ Flow n (rise l y) v ∧
      Routes n (Adjust w k f) (Adjust w k g) (Adjust w k i) (Adjust w k j) := by
  rcases h with ⟨h,g⟩|⟨g,h⟩
  · obtain ⟨_,_,_,_,rfl,e,u⟩ := h rfl
    obtain ⟨_,_,rfl,s,v⟩ := g.2 rfl
    obtain ⟨_,rfl,l⟩ := s.abs
    cases rel with
    | erase z => exact (z sb).elim
    | app _ r _ =>
      cases r with
      | erase z => exact (z sb.left).elim
      | abs =>
        obtain ⟨w,k,z⟩ := u rfl
        exact ⟨_,_,_,_,_,_,_,_,_,_,_,zero,w,k,rfl,rfl,e,by rwa [riseZero],
          .inl ⟨z,adjustFlow l w k⟩⟩
  obtain ⟨_,_,_,_,rfl,e,u⟩ := h rfl
  obtain ⟨_,_,rfl,s,v⟩ := g.2 rfl
  obtain ⟨_,rfl,l⟩ := s.abs
  cases rel with
  | erase z => exact (z sb).elim
  | app _ r _ =>
    cases r with
    | erase z => exact (z sb.left).elim
    | abs =>
      obtain ⟨w,k,z⟩ := u rfl
      exact ⟨_,_,_,_,_,_,_,_,_,_,zero,_,w,k,rfl,rfl,by rwa [riseZero],e,
        .inr ⟨adjustFlow l w k,z⟩⟩

end Events

end RangeH.Marks.Clock
