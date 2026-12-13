import RangeH.Capture
import RangeH.Guard

namespace RangeH
open Tm Guard

/-- Evidence about the one relevant branch of a term. The sequences in
this proof record may be noncomputable. Only the initial term is executed. -/
structure Trail where
  state : Nat → Tm
  bit : Nat → Bool
  closed : Closed (state 0)
  advance : ∀ n, H (next (state n) (bit n)) (state (n+1))
  keep : ∀ n, H (ap (act (state n) (bit n)) ident) ident
  kill : ∀ n, H (ap (act (state n) (bit n)) bot) bot
  off : ∀ n x y, H (child (state n) x (!(bit n))) (child (state n) y (!(bit n)))

namespace Trail

variable (p : Trail)

def xi := ap (ap drive drive) (p.state 0)

theorem closedXi : Closed p.xi := ⟨⟨driveClosed,driveClosed⟩,p.closed⟩

def carry (x : Tm) : Nat → Tm
  | 0 => x
  | n+1 => ap (act (p.state n) (p.bit n)) (carry x n)

theorem idAt (n) : H (p.carry ident n) ident := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (H.app (.refl _) ih).trans (p.keep n)

theorem botAt (n) : H (p.carry bot n) bot := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (H.app (.refl _) ih).trans (p.kill n)

theorem along (x : Tm) (k n : Nat) {s u} (e : H s (p.state n)) (h : H u (p.carry x n)) :
    H (walk s u (List.ofFn (fun i : Fin k => p.bit (n+i.val)))) (p.carry x (n+k)) := by
  induction k generalizing s u n with
  | zero => simpa [walk] using h
  | succ k ih =>
    have a : H (next s (p.bit n)) (p.state (n+1)) :=
      (H.app (.app e (.refl _)) (.refl _)).trans (p.advance n)
    have b : H (ap (act s (p.bit n)) u) (p.carry x (n+1)) :=
      .app (.app (.app e (.refl _)) (.refl _)) h
    rw [List.ofFn_succ]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,walk]
    simpa only [Nat.add_assoc, Nat.add_comm 1] using ih (n+1) a b

theorem meet {x y} (hx : Closed x) (hy : Closed y) (h : H (ap p.xi x) (ap p.xi y)) :
    ∃ n, H (p.carry x n) (p.carry y n) := by
  obtain ⟨k,e⟩ := Guard.trace p.closed hx hy h p.bit
  have ax := p.along x k 0 (H.refl _) (H.refl _)
  have ay := p.along y k 0 (H.refl _) (H.refl _)
  simp only [Nat.zero_add,carry] at ax ay
  exact ⟨k,ax.symm.trans (e.trans ay)⟩

theorem distinct : ¬ H (ap p.xi ident) (ap p.xi bot) := by
  intro h
  obtain ⟨k,e⟩ := p.meet ci co h
  exact H.neBot ((p.idAt k).symm.trans (e.trans (p.botAt k)))

theorem backStep (n x y) (h : H (tree (p.state (n+1)) (p.carry x (n+1)))
    (tree (p.state (n+1)) (p.carry y (n+1)))) :
    H (tree (p.state n) (p.carry x n)) (tree (p.state n) (p.carry y n)) := by
  have z : H (child (p.state n) (p.carry x n) (p.bit n))
      (child (p.state n) (p.carry y n) (p.bit n)) :=
    (treeCongr (p.advance n) (.refl _)).trans
      (h.trans (treeCongr (p.advance n).symm (.refl _)))
  have w := p.off n (p.carry x n) (p.carry y n)
  refine (unfoldTree _ _).eqH.trans (H.trans ?_ (unfoldTree _ _).eqH.symm)
  cases b : p.bit n <;> rw [b] at z w
  · exact boxCongr z w
  · exact boxCongr w z

theorem rewind (n x y) (h : H (tree (p.state n) (p.carry x n))
    (tree (p.state n) (p.carry y n))) : H (ap p.xi x) (ap p.xi y) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (p.backStep n x y h)

theorem merge {x y n} (h : H (p.carry x n) (p.carry y n)) : H (ap p.xi x) (ap p.xi y) :=
  p.rewind n x y (treeCongr (.refl _) h)

def Complete := ∀ x, Closed x → ∃ n, Result (p.carry x n)

theorem exhaustive (all : p.Complete) {x} (hx : Closed x) :
    H (ap p.xi x) (ap p.xi ident) ∨ H (ap p.xi x) (ap p.xi bot) := by
  obtain ⟨n,h|h⟩ := all x hx
  · exact .inl (p.merge (h.trans (p.idAt n).symm))
  · exact .inr (p.merge (h.trans (p.botAt n).symm))

theorem monotone (all : p.Complete) (ctx : Tm) (hc : Bdd 1 ctx)
    (h : H (ap p.xi (inst ctx bot)) (ap p.xi ident)) :
    H (ap p.xi (inst ctx ident)) (ap p.xi ident) := by
  have cl : ∀ {x}, Closed x → Closed (inst ctx x) := by
    intro x hx
    apply hc.mapSub
    intro i hi
    cases i with
    | zero => exact hx
    | succ i => omega
  rcases p.exhaustive all (cl ci) with e|e
  · exact e
  obtain ⟨n,en⟩ := p.meet (cl ci) co e
  have pos : Sol (p.carry (inst ctx bot) n) := by
    apply Classical.byContradiction
    intro bad
    exact p.distinct (h.symm.trans (p.merge ((H.toBot bad).trans (p.botAt n).symm)))
  have up : Approx (p.carry (inst ctx bot) n) (p.carry (inst ctx ident) n) := by
    clear en pos
    induction n with
    | zero => exact (Shape.refl false ctx).plug (.erase not_sol_bot (by simp))
    | succ n ih => exact .app (Shape.refl _ _) ih
  exact (not_sol_bot ((en.trans (p.botAt n)).sol (up.sol pos))).elim

end Trail
end RangeH
