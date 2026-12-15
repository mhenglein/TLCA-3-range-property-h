import extension.TwoEventPivot

/- A change anywhere in a structural interval admits a sharp cut.
   All the extra live leaves of that cut change the same colour. -/
namespace RangeH.Marks.Clock.TwoEvent.Track
open Tm Frontier Words Words.Tree

variable {c : Colour} {x y z a b : Tm} {p : Addr} {i : Nat} {s : Band}

def Colour.other (c : Colour) : Colour where
  on x := ¬ c.on x
  congr := by intro _ _ e; exact not_congr (c.congr e)

private theorem allDead (t : Tm) : ∃ v, raw v = t ∧ ¬ Sol (erase [] v) := by
  induction t with
  | v i => exact ⟨leaf i [[]],rfl,by simpa [erase] using not_sol_bot⟩
  | lam _ h =>
    obtain ⟨_,a,b⟩ := h
    exact ⟨abs _,congrArg lam a,fun s => by cases s with | under s => exact b s⟩
  | ap _ _ h g =>
    obtain ⟨t,a,b⟩ := h
    obtain ⟨u,d,_⟩ := g
    exact ⟨app t u,by rw [raw,a,d],fun s => b s.left⟩

private theorem putMarks (a : Approx x y) : ∃ t, raw t = y ∧ Twin x (erase [] t) := by
  induction a with
  | @erase _ y h =>
    obtain ⟨_,a,b⟩ := allDead y
    exact ⟨_,a,.erase h (fun _ => b)⟩
  | var i => exact ⟨leaf i [],rfl,by simp [erase]; exact .var _⟩
  | abs _ i =>
    obtain ⟨_,a,b⟩ := i
    exact ⟨abs _,congrArg lam a,.abs b⟩
  | app _ _ i j =>
    obtain ⟨t,a,b⟩ := i
    obtain ⟨u,d,e⟩ := j
    exact ⟨app t u,by rw [raw,a,d],.app b e⟩

theorem findFocus (h : Approx x y) (a : c.on x) (b : ¬ c.on y) :
    ∃ s, Refines c x y s ∧ Sharp c s.low s.high := by
  obtain ⟨t,rfl,g⟩ := putMarks h
  obtain ⟨p,i,_,l,r,_,_,cut,j,k,u,v⟩ :=
    toggle (P := c.on) t ((c.congr g.eqH).mp a) b
  have w : Focus c l r p i := ⟨cut,u,v⟩
  obtain ⟨d,e,lo,hi,f,s⟩ := w.sharpen
  exact ⟨⟨d,e,p,i⟩,⟨approxTrans (forgetTwin g) (approxTrans j (forgetTwin lo)),f,
    approxTrans hi k⟩,s⟩

theorem Refines.shape (f : Refines c x y s) : Approx x y :=
  approxTrans f.1 (approxTrans f.2.1.cut.prunes f.2.2)

theorem Refines.enlarge (f : Refines c x y s) (l : Approx a x) (r : Approx y b) :
    Refines c a b s :=
  ⟨approxTrans l f.1,f.2.1,approxTrans f.2.2 r⟩

theorem Sharp.localChange {C : Tm → Tm} (v : Sharp c x (C y)) (p : Slot C)
    (b : Approx x (C bot)) (k : Minimum.Present C y)
    (l : Approx z y) (w : ¬ Twin z y) : c.on (C z) :=
  v (approxTrans b (p.approx (blank _))) (p.approx l)
    (fun e => w (k.cancel p e.flip).flip)

theorem Sharp.localNecessary {C : Tm → Tm} (v : Sharp c x (C y)) (p : Slot C)
    (b : Approx x (C bot)) (k : Minimum.Present C y)
    (n : ¬ c.on (C y)) (l : Approx z y) (w : H z y) : Twin z y :=
  Classical.byContradiction fun h => n ((c.congr (p.eqH w)).mp (v.localChange p b k l h))

theorem Sharp.each (v : Sharp c x y) (b : Approx x y) (a : Live y p) (h : ¬ Live x p) :
    ∃ i z, Cut p i y z ∧ Approx x z ∧ c.on z := by
  have aux {t p} (l : Live t p) : ∃ i z, Cut p i t z := by
    induction l with
    | here i => exact ⟨_,_,.here i⟩
    | under _ g => obtain ⟨_,_,r⟩ := g; exact ⟨_,_,.under r⟩
    | left _ _ g => obtain ⟨_,_,r⟩ := g; exact ⟨_,_,.left _ r⟩
    | right _ _ g => obtain ⟨_,_,r⟩ := g; exact ⟨_,_,.right _ r⟩
  obtain ⟨i,z,t⟩ := aux a
  obtain ⟨u,rfl,rfl,_,q⟩ := t.mark
  have j : Approx x (erase [] u) := by
    apply Classical.byContradiction
    intro g
    obtain ⟨r,w,m,k,l⟩ := (usesIff b).mpr g
    exact h (q r w k l ▸ m)
  exact ⟨_,_,t,j,v j t.prunes (fun e => t.missing (a.mono (forgetTwin e.flip)))⟩

end RangeH.Marks.Clock.TwoEvent.Track
