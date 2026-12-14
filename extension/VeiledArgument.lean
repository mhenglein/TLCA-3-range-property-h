import extension.Veil
import extension.EtaPieces

/- When a target argument is reached through a variable expansion,
   first recover the unexpanded prefix. A bare variable endpoint
   already makes the original comparison agree. -/
namespace RangeH.Marks.Clock
open L Frontier
namespace Events

variable {x y a b u v : L} {n d : Nat} {σ τ : MapL} {C : Tm → Tm} {c : Aim}

theorem anchored {x y a b : Tm} (l : Approx x y) (i : H x a) (j : H y b) (r : Approx b a)
    (bad : ¬ c.agrees x y a b) : Sol x ∧ Sol b ∧ Rooted a ∧ Rooted b := by
  have xy := toBelow l
  have yb := Below.eq j
  have ax := Below.eq i.symm
  have bx := (toBelow r).trans ax
  have live : Sol x := by
    apply Classical.byContradiction
    intro t
    have z := fun s => t (i.symm.sol s)
    have f := fun s => z (r.sol s)
    have q : Sync x y := ⟨0,.erase t (fun _ s => f (j.sol s))⟩
    apply bad
    cases c with
    | equal => exact q.eqH
    | source => exact q
    | target => exact ⟨0,.erase f (fun _ => z)⟩
    | interval => exact fun _ _ h => (H.toBot f).trans (H.toBot (fun t => z (h.sol t))).symm
  have root : Rooted b := by
    intro k e
    have atX := redNormalAbove e (.var _) bx
    apply bad
    cases c with
    | equal => exact (syncOfNormal atX (.var _) l).eqH
    | source => exact syncOfNormal atX (.var _) l
    | target => exact syncOfNormal e (.var _) r
    | interval => exact fun _ h _ => (syncOfNormal e (.var _) h).eqH
  exact ⟨live,j.sol (l.sol live),
    fun k e => root k (redNormalAbove e (.var _) (ax.trans (xy.trans yb))),root⟩

theorem Veil.segment (vs : Veil σ) (t : Sol a.raw) (e : Rooted a.raw)
    (p : Segment (fill σ a) u) : ∃ v, Segment a v ∧ u = fill σ v := by
  generalize h : fill σ a = x at p
  induction p generalizing a with
  | nil => exact ⟨_,.nil _,h.symm⟩
  | step d _ ih =>
    cases h
    obtain ⟨_,r⟩ := runExists t
    cases r with
    | stop q =>
      cases vs.run (.stop q) e with
      | stop f => exact (f.noPop d).elim
    | next k _ =>
      cases ((k.substitute σ).unique d).2
      obtain ⟨_,j,f⟩ := ih (t.fwd k.red) (fun _ w => e _ (k.red.trans w)) rfl
      exact ⟨_,.step k j,f⟩

theorem Lands.eqH (h : Lands n x a) : H x.raw a.raw := by
  obtain ⟨_,_,i,k⟩ := h
  have d := k.raw
  rw [rawRise] at d
  exact d.eqH.trans i.red.eqH.symm

theorem ReturnsTo.base (h : ReturnsTo n x y (fill σ a) (fill τ b))
    (vs : Veil σ) (vt : Veil τ) : H x.raw a.raw ∧ H y.raw b.raw := by
  rcases h with ⟨i,j⟩|⟨i,j⟩
  · exact ⟨i.eqH.trans vs.red.eqH,j.raw.eqH.trans vt.red.eqH⟩
  exact ⟨i.raw.eqH.trans vs.red.eqH,j.eqH.trans vt.red.eqH⟩


theorem ReturnsTo.align (h : ReturnsTo n x y (fill σ a) (fill τ b))
    (vs : Veil σ) (vt : Veil τ) (k : Link (Spread d) b a)
    (s : Sol b.raw) (ra : Rooted a.raw) (rb : Rooted b.raw) :
    ∃ u v i w, Turns i a.raw u.raw ∧ Turns i b.raw v.raw ∧ Link (Spread d) v u ∧
      Routes n (rise w x) (rise w y) (fill σ (rise w u)) (fill τ (rise w v)) := by
  have same (r : Rank) : join r r = r := by simp [join]
  rcases h with ⟨⟨u,r,e,p⟩,q⟩|⟨p,⟨v,r,e,q⟩⟩
  · obtain ⟨_,g,rfl⟩ := vs.segment (k.raw.sol s) ra e
    obtain ⟨v,_,f,l,h',k'⟩ := g.backward (spreadStable d) k s
    refine ⟨_,_,_,r,k',h',l,?_⟩
    rw [fillRise,fillRise]
    refine .inr ⟨?_,_,_,.nil _,q.raise r,(f.fillWith τ).raised r⟩
    simpa only [riseRise,same] using p.raise r
  obtain ⟨_,g,rfl⟩ := vt.segment s rb e
  obtain ⟨u,_,f,l,h',k'⟩ := g.forward (spreadStable d) k s
  refine ⟨_,_,_,r,k',h',l,?_⟩
  rw [fillRise,fillRise]
  refine .inl ⟨⟨_,_,.nil _,p.raise r,(f.fillWith σ).raised r⟩,?_⟩
  simpa only [riseRise,same] using q.raise r

theorem ReturnsTo.undoOpen (h : ReturnsTo n x y (fill σ a) (fill τ b))
    (vs : Veil σ) (vt : Veil τ) (s : Slot C) (l : Approx x.raw y.raw) (r : Link (Spread d) b a)
    (f : ∀ u v w, Routes n (rise w x) (rise w y) (fill σ (rise w u)) (fill τ (rise w v)) →
      Link (Spread d) (rise w v) (rise w u) →
      Focus c C (rise w x).raw (rise w y).raw (rise w u).raw (rise w v).raw) :
    Focus c C x.raw y.raw a.raw b.raw := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,j⟩ := h.base vs vt
  obtain ⟨t,z,ra,rb⟩ := anchored (c := c) l i j r.raw (fun e => bad (Focus.lift s l r.raw e))
  obtain ⟨_,_,_,w,i,j,k,e⟩ := h.align vs vt r z ra rb
  apply bad
  apply Focus.undo s l t (.nil _) (.nil _) r.raw z i j
  simpa only [rawRise] using f _ _ w e (Link.raise (spreadStable _) k ((spreadStable d).same w))

end Events

end RangeH.Marks.Clock
