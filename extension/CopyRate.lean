import extension.Transport
import extension.Rate

/- If comparison fails to be antisymmetric, loss of lifting recurs
   within a fixed number of complete developments. -/
namespace RangeH.Marks
open Frontier

variable {a b x y z : Tm}

theorem structuralLift (p : Approx a b) : Liftable a b :=
  ⟨a,.red (.refl _),p⟩

theorem liftInterval (p : Liftable z x) (e : Approx x y) (d : Approx y z) :
    H x y := (structuralLift e).antisymm ((structuralLift d).trans p)

/-- Every stage has later stages from which even lifting with a final
    structural enlargement is impossible. The same c works throughout. -/
theorem liftRate (l : Below a b) (r : Below b a) (ne : ¬ H a b) :
    ∃ c, 0 < c ∧ ∀ n w, Red (passes (n+c) a) w → ¬ Liftable w (passes n a) := by
  obtain ⟨_,_,_,u,v,t,e,d⟩ := sandwich l r
  obtain ⟨c,p⟩ := t.cofinal
  refine ⟨c+1,Nat.zero_lt_succ _,?_⟩
  intro n w h k
  rw [← Nat.add_assoc] at h
  have f : Red (passes (n+c) a) w := by
    rw [Nat.add_comm (n+c),passesSum] at h
    exact (passesRed _ 1).trans h
  obtain ⟨i,j,m,q,g,s⟩ := repeatInterval u v e d p n f
  have back : Liftable w i := k.trans ⟨_,.red m,.refl _ _⟩
  exact ne (((passesRed _ _).trans m).eqH.trans
    ((liftInterval back g s).trans ((passesRed _ _).trans q).eqH.symm))

end RangeH.Marks
