import extension.Focused

/- A root event can include events in the operator, which can
   themselves include further events. Keep the depth of the
   particular call whose argument is required. -/
namespace RangeH.Marks.Clock
open L Frontier

inductive During : Nat → Tm → Tm → Prop where
  | here (f a) : During 0 (.ap f a) (.ap f a)
  | inner {f a x y z n d} : Turns n f x → Turn x y → During d x z →
      During (d+1) (.ap f a) z

namespace Events

inductive Nest (m : Nat) : Nat → L → Tm → Prop where
  | here (p f a) : Nest m 0 (ap p f a) (ap p f a).raw
  | inner {p f a rs i d z} : Run f rs → i < rs.length → m ≤ height (score f i) →
      Nest m d (state f i) z → Nest m (d+1) (ap p f a) z

variable {m n d k : Nat} {x y u v : L} {z t : Tm} {r : Rank}

theorem Nest.during (h : Nest m d x z) : During d x.raw z := by
  induction h with
  | here => exact .here _ _
  | inner e l _ _ i =>
    obtain ⟨_,w⟩ := available e l
    exact .inner (reached e (Nat.le_of_lt l)) w i

theorem Nest.live (h : Nest m d x z) (s : Sol x.raw) : Sol z := by
  induction h with
  | here => exact s
  | inner e l _ _ i => exact i (s.left.fwd (located e (Nat.le_of_lt l)))

theorem Nest.across {R} (h : Nest m d x z) (e : Link R x y) (s : Sol x.raw)
    (a : Stable R) (b : ∀ ⦃p q⦄, R p q → m ≤ height p → n ≤ height q) :
    ∃ t, Nest n d y t ∧ Approx z t ∧ Parts z t := by
  induction h generalizing y with
  | here =>
    cases e with
    | erase w => exact (w s).elim
    | app _ g w =>
      exact ⟨_,.here ..,.app g.raw w.raw,Parts.apps.mpr
        ⟨Directed.below ⟨_,_,.refl _,.refl _,g.raw⟩,Directed.below ⟨_,_,.refl _,.refl _,w.raw⟩⟩⟩
  | inner h l c _ ih =>
    cases e with
    | erase w => exact (w s).elim
    | app _ g _ =>
      obtain ⟨_,w,r⟩ := g.run a s.left h
      have v := compare a g s.left h (Nat.le_of_lt l)
      obtain ⟨_,u,t⟩ := ih v.1 (s.left.fwd (located h (Nat.le_of_lt l)))
      exact ⟨_,.inner w (Nat.lt_of_lt_of_eq l (ends r)) (b (v.2 l) c) u,t⟩

theorem Nest.same (h : Nest m d x z) (e : Link Eq x y) (s : Sol x.raw) :
    ∃ t, Nest m d y t ∧ Approx z t ∧ Parts z t :=
  h.across e s stableEq (by rintro _ _ rfl; exact id)

theorem Nest.project (h : Nest m d x z) (e : Split n x y) (s : Sol x.raw) (le : n ≤ m) :
    ∃ t, Nest m d y t ∧ Parts z t := by
  induction h generalizing y with
  | here =>
    obtain ⟨_,_,rfl,g,k⟩ := e.2 rfl
    exact ⟨_,.here ..,Parts.apps.mpr ⟨.eq g.raw.eqH,.eq k.raw.eqH⟩⟩
  | inner h l c _ ih =>
    obtain ⟨_,_,rfl,g,_⟩ := e.2 rfl
    obtain ⟨_,w⟩ := runExists (s.left.fwd g.raw)
    obtain ⟨_,r⟩ := projection g h w
    obtain ⟨j,b,rfl⟩ := r.all _ l (Nat.le_trans le c)
    obtain ⟨_,u,t⟩ := ih (r.split j b) (s.left.fwd (located h (Nat.le_of_lt l)))
    exact ⟨_,.inner w b (by rwa [← r.rank j b]) u,t⟩

theorem Nest.pull (h : Nest m d y z) (e : Split n x y) (s : Sol x.raw) :
    ∃ t, Nest m d x t ∧ Parts z t := by
  have start {x : L} {p f a} (e : Split n x (ap p f a)) :
      ∃ g b, x = ap p g b ∧ Flow n g f ∧ Flow n b a := by
    cases x with
    | v => cases e.1.atVar
    | lam => obtain ⟨_,l,_⟩ := e.1.abs; cases l
    | ap =>
      obtain ⟨_,_,l,g,k⟩ := e.2 rfl
      cases l
      exact ⟨_,_,rfl,g,k⟩
  induction h generalizing x with
  | here =>
    obtain ⟨_,_,rfl,g,k⟩ := start e
    exact ⟨_,.here ..,Parts.apps.mpr ⟨.eq g.raw.eqH.symm,.eq k.raw.eqH.symm⟩⟩
  | inner h l c _ ih =>
    obtain ⟨_,_,rfl,g,_⟩ := start e
    obtain ⟨_,w⟩ := runExists s.left
    obtain ⟨_,r⟩ := projection g w h
    have u := r.bound _ l
    obtain ⟨_,a,t⟩ := ih (r.split _ l) (s.left.fwd (located w (Nat.le_of_lt u)))
    exact ⟨_,.inner w u (by rwa [r.rank _ l]) a,t⟩

end Events

end RangeH.Marks.Clock
