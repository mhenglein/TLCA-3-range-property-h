import extension.MarkDriver

/- Reflect comparisons on stable payloads by descent of a finite witness.
   No antisymmetry assumption is needed for the ambient preorder. -/
namespace RangeH.Marks
open Tm Guard Code Frontier

def Stable (p : Route) (x : Tm) := ∀ n, H (ap (act (p.state n) (p.bit n)) x) x

theorem reflectAux (p : Route) {u₀ v₀ : Tm} (su : Stable p u₀) (sv : Stable p v₀) (bound : Nat) (n : Nat) {s x y a b}
    (hs : Closed s) (hx : Closed x) (hy : Closed y)
    (state : H s (p.state n)) (ix : H x u₀) (oy : H y v₀)
    (r : Red (tree s x) a) (t : Red (tree s y) b)
    (e : Approx a b) (lt : depth a < bound) : Below u₀ v₀ := by
  induction bound generalizing n s x y a b with
  | zero => omega
  | succ d ih =>
    have h := (treeSol s x).fwd r
    rcases viewTree hs hx r with ⟨f,u,rfl,ru⟩ | ⟨a₀,a₁,rfl,r₀,r₁⟩ <;>
      rcases viewTree hs hy t with ⟨g,v',rfl,tv⟩ | ⟨b₀,b₁,rfl,t₀,t₁⟩
    · cases e with
      | erase k _ => exact (k h).elim
      | app _ k =>
        exact (Below.congr ix oy).mp (Directed.below ⟨_,_,ru,tv,k⟩)
    · cases e with | erase k _ => exact (k h).elim
    · cases e with | erase k _ => exact (k h).elim
    · have step (i : Bool) (eq : p.bit n = i) {u v}
          (a' : Red (child s x i) u) (b' : Red (child s y i) v)
          (j : Approx u v) (l : depth u < d) : Below u₀ v₀ := by
        subst i
        have k : H (act s (p.bit n)) (act (p.state n) (p.bit n)) :=
          .app (.app state (.refl _)) (.refl _)
        exact ih (n+1) (nextClosed hs _) (x := ap (act s (p.bit n)) x)
          (y := ap (act s (p.bit n)) y) ⟨actClosed hs _,hx⟩ ⟨actClosed hs _,hy⟩
          ((H.app (.app state (.refl _)) (.refl _)).trans (p.advance n))
          ((H.app k ix).trans (su n)) ((H.app k oy).trans (sv n)) a' b' j l
      have pair := rawApprox e
      simp only [raw,depth] at lt
      cases hi : p.bit n with
      | false => exact step false hi r₀ t₀ pair.1 (by omega)
      | true => exact step true hi r₁ t₁ pair.2 (by omega)

theorem reflect (p : Route) {x y : Tm} (cx : Closed x) (cy : Closed y)
    (sx : Stable p x) (sy : Stable p y) :
    Below (ap p.xi x) (ap p.xi y) ↔ Below x y := by
  constructor
  · intro h
    obtain ⟨a,_,r,t,e⟩ := h.directed
    exact reflectAux p sx sy _ 0 p.closed cx cy (.refl _) (.refl _) (.refl _) r t e
      (Nat.lt_succ_self (depth a))
  · exact fun h => .app (.refl _) h

theorem belowSol {x y} (h : Below x y) (s : Sol x) : Sol y := by
  obtain ⟨_,_,r,t,e⟩ := h.directed
  exact (e.sol (s.fwd r)).back t

theorem tokenClosed {a} (ca : Closed a) : Closed (token a) :=
  ⟨Nat.zero_lt_succ _,embed ca _⟩

theorem readToken {a} (ca : Closed a) : H (ap (token a) ident) a := by
  have r := H.beta (label a) ident
  rw [inst,label,sub,ca.fixed] at r
  exact r.trans (H.beta (v 0) a)

theorem tokenOrder {a b} (ca : Closed a) (cb : Closed b) :
    Below (token a) (token b) ↔ Below a b := by
  constructor
  · exact fun h => (Below.congr (readToken ca) (readToken cb)).mp (.app h (.refl _))
  · exact fun h => .abs (.app (.refl _) h)

/-- The output on a marked token retains the entire order on the tags. -/
theorem imageOrder (p : Route) {a b} (ca : Closed a) (cb : Closed b) :
    Below (ap p.xi (token a)) (ap p.xi (token b)) ↔ Below a b :=
  (reflect p (tokenClosed ca) (tokenClosed cb) (fun n => p.keep n _ ca)
     (fun n => p.keep n _ cb)).trans (tokenOrder ca cb)

theorem aboveBottom (p : Route) {a} (ca : Closed a) :
    ¬ Below (ap p.xi (token a)) (ap p.xi bot) := by
  intro h
  have lo := (reflect p (tokenClosed ca) co (fun n => p.keep n _ ca) p.kill).mp h
  exact not_sol_bot (belowSol lo (.under (.app (.var 0 _))))

end RangeH.Marks
