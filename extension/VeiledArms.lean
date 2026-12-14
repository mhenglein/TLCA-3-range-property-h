import extension.ExposedBody

/- The argument of the later call may still have a prefix to run.
   In the body, a returning substitution absorbs that same prefix. -/
namespace RangeH.Marks.Clock.Events
open L Frontier

variable {x y a b f g u v : L} {i j n d : Nat} {p q r t : Rank} {c e : Mode}
  {rs : List Rank} {σ τ : MapL}

def VeiledLaterBody (n : Nat) (x a : L) (σ : MapL) :=
  ∀ ⦃p x₀ u q g v⦄, x = ap p x₀ u → a = ap q g v →
    Lands n u (fill σ v) ∧ ∀ ⦃fs gs r c f s e t⦄,
      Run x₀ fs → state x₀ fs.length = lam r c f → Run g gs → state g gs.length = lam s e t →
      ∃ w σ', Veil σ' ∧ Route n (rise w f) (rise w (fill σ' t))

theorem veiledLaterBody (h : Run x rs) (pos : i ≤ rs.length) (le : i < j)
    (w : PureSend (j-i) (state x i).raw) (vs : Veil σ)
    (e : Split n (state x j) (fill σ a)) : VeiledLaterBody n (state x i) a σ := by
  rintro p x₀ u q g v eq rfl
  obtain ⟨_,k,_⟩ := tail h pos
  have z : state x j = state (state x i) (j-i) := by rw [← add,Nat.add_sub_of_le (by omega)]
  rw [z,eq] at e
  rw [eq] at w k
  generalize diff : j-i = l at e w
  cases l with
  | zero => omega
  | succ l =>
    obtain ⟨_,_,_,_,d,b⟩ := sendsAt k w.sends
    obtain ⟨_,_,a',h',v'⟩ := e.2 d
    rw [fill] at a'
    cases a'
    obtain ⟨_,m,s⟩ := b.project v'
    refine ⟨⟨_,_,m,s⟩,?_⟩
    intro _ _ _ _ _ _ _ _ rf ef rg eg
    exact exposedBodyRoute rf ef k w d vs rg eg h'

def VeiledArms (n : Nat) (x y a b : L) (σ τ : MapL) :=
  (VeiledLaterBody n x a σ ∧ Split n y (fill τ b)) ∨
  (Split n x (fill σ a) ∧ VeiledLaterBody n y b τ)

/-- On the unshifted side both operators can run to completion.
    The residual flow then relates the bodies. -/
private theorem directBody {fs gs : List Rank} {b t' : L}
    (h : Split n (ap p f x) (fill σ (ap q g u))) (vs : Veil σ)
    (rf : Run f fs) (ef : state f fs.length = lam r c b)
    (rg : Run g gs) (eg : state g gs.length = lam t e t') :
    Flow n b (fill (shiftL σ) t') ∧ Flow n x (fill σ u) := by
  obtain ⟨_,_,eq,a,w⟩ := h.2 rfl
  rw [fill] at eq
  cases eq
  have root : Rooted g.raw := by
    intro i k
    obtain ⟨_,d⟩ := endsAtVariable rg k
    rw [eg] at d
    cases d
  have z := (finish rf a (vs.run rg root)).1
  rw [ef,vs.state rg root (Nat.le_refl _),eg,fill] at z
  obtain ⟨_,j,k⟩ := z.abs
  cases j
  exact ⟨k,w⟩

theorem VeiledArms.align {px py pa pb rx ry ra rb : Rank} {cx cy ca cb : Mode}
    {xs ys as' bs : List Rank} {i j k l : L}
    (h : VeiledArms n (ap px x f) (ap py y g) (ap pa a u) (ap pb b v) σ τ)
    (vs : Veil σ) (vt : Veil τ)
    (hx : Run x xs) (ex : state x xs.length = lam rx cx i)
    (hy : Run y ys) (ey : state y ys.length = lam ry cy j)
    (ha : Run a as') (ea : state a as'.length = lam ra ca k)
    (hb : Run b bs) (eb : state b bs.length = lam rb cb l) :
    ReturnsTo n f g (fill σ u) (fill τ v) ∧
    ∃ w σ' τ', Veil σ' ∧ Veil τ' ∧
      Routes n (rise w i) (rise w j) (rise w (fill σ' k)) (rise w (fill τ' l)) := by
  rcases h with ⟨later,now⟩|⟨now,later⟩
  · obtain ⟨bod,arg⟩ := directBody now vt hy ey hb eb
    obtain ⟨a',back⟩ := later rfl rfl
    obtain ⟨w,s,v,r⟩ := back hx ex ha ea
    exact ⟨.inl ⟨a',arg⟩,w,s,_,v,vt.shift,.inl ⟨r,bod.raise w⟩⟩
  obtain ⟨bod,arg⟩ := directBody now vs hx ex ha ea
  obtain ⟨a',back⟩ := later rfl rfl
  obtain ⟨w,s,v,r⟩ := back hy ey hb eb
  exact ⟨.inr ⟨arg,a'⟩,w,_,s,vs.shift,v,.inr ⟨bod.raise w,r⟩⟩

end RangeH.Marks.Clock.Events
