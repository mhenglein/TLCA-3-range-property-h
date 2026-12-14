import extension.OperatorWork

/- Give the two coordinates a common bound on their absolute
   differences, so a shifted position can be followed both ways. -/
namespace RangeH.Marks.Clock
open L Frontier

def Spread (d : Nat) (p q : Rank) : Prop := Skew d p q ∧ Skew d q p

variable {d i j m n : Nat} {p q : Rank} {x y t u f g a b : L} {rs ps : List Rank}

theorem spreadStable (d : Nat) : Stable (Spread d) := by
  have s := skewStable d
  exact ⟨fun _ => ⟨s.same _,s.same _⟩,fun h k => ⟨s.sup h.1 k.1,s.sup h.2 k.2⟩,
    fun h c => ⟨s.next h.1 c,s.next h.2 c⟩⟩

theorem Spread.heights (h : Spread d p q) :
    height p ≤ height q + (d+d) ∧ height q ≤ height p + (d+d) := by
  simp only [Spread,Skew,height] at *
  omega

private theorem skewOf {c} (h : Allows (Spread d) c) : Allows (Skew d) c := by
  cases c with
  | some c => exact (skewStable _).fixed c
  | none =>
    cases d with
    | zero => exact autoSkew
    | succ k =>
      have a : Spread (k+1) zero ⟨0,k+1⟩ := by simp [Spread,Skew,zero]
      have z := (h a).1.2
      simp [tick,zero] at z
      omega

theorem Link.skew (h : Link (Spread d) x y) : Link (Skew d) x y := by
  induction h with
  | erase e => exact .erase e
  | var _ e => exact .var _ e.1
  | app e _ _ i j => exact .app e.1 i j
  | abs e _ i => exact .abs ⟨e.1.1,skewOf e.2⟩ i

private def total : L → Nat
  | v p _ => height p
  | lam p _ b => height p + total b
  | ap p f a => height p + total f + total a

theorem spreadPlain (e : Approx x.raw y.raw) (h : Plain x) (k : Plain y) :
    ∃ d, Link (Spread d) x y := by
  obtain ⟨_,l⟩ := linkPlain e h k
  have two {d : Nat} {p q : Rank} (b : height p + height q ≤ d) : Spread d p q := by
    simp only [Spread,Skew,height] at *
    omega
  suffices ∀ c, total x + total y ≤ c → Link (Spread c) x y from ⟨_,this _ (Nat.le_refl _)⟩
  clear e k
  induction l with
  | erase g => exact fun _ _ => .erase g
  | var => exact fun _ le => .var _ (two le)
  | abs _ _ i =>
    intro c le
    obtain ⟨rfl,t⟩ := h
    rw [total,total] at le
    exact .abs ⟨two (by omega),(spreadStable _).fixed _⟩ (i t c (by omega))
  | app _ _ _ i j =>
    intro c le
    rw [total,total] at le
    exact .app (two (by omega)) (i h.1 c (by omega)) (j h.2 c (by omega))

namespace Events

theorem Hot.project (e : Split n x y) (s : Sol x.raw) (b : n ≤ m) :
    Hot m x ↔ Hot m y := by
  constructor
  · rintro ⟨_,_,_,_,i,rfl,u,l,k⟩
    obtain ⟨_,_,rfl,w,_⟩ := e.2 rfl
    obtain ⟨_,v⟩ := runExists (s.left.fwd w.raw)
    obtain ⟨_,p⟩ := projection w u v
    obtain ⟨j,d,rfl⟩ := p.all i l (Nat.le_trans b k)
    exact ⟨_,_,_,_,_,rfl,v,d,by rwa [← p.rank j d]⟩
  rintro ⟨_,_,_,_,i,rfl,u,l,k⟩
  cases x with
  | v => cases e.1.atVar
  | lam => obtain ⟨_,z,_⟩ := e.1.abs; cases z
  | ap =>
    obtain ⟨_,_,z,w,_⟩ := e.2 rfl
    cases z
    obtain ⟨_,v⟩ := runExists s.left
    obtain ⟨_,p⟩ := projection w v u
    exact ⟨_,_,_,_,_,rfl,v,p.bound i l,by rwa [p.rank i l]⟩

theorem Hot.across {R} (k : Stable R) (e : Link R x y) (s : Sol x.raw)
    (u : ∀ ⦃p q⦄, R p q → m ≤ height p → n ≤ height q)
    (v : ∀ ⦃p q⦄, R p q → m ≤ height q → n ≤ height p) :
    (Hot m x → Hot n y) ∧ (Hot m y → Hot n x) := by
  cases e with
  | erase d => exact (d s).elim
  | var | abs => constructor <;> rintro ⟨_,_,_,_,_,w,_⟩ <;> cases w
  | app _ h _ =>
    obtain ⟨_,a⟩ := runExists s.left
    obtain ⟨_,b,r⟩ := h.run k s.left a
    have z := ends r
    constructor
    · rintro ⟨_,_,_,_,i,l,f,d,g⟩
      cases l
      cases f.unique a
      exact ⟨_,_,_,_,i,rfl,b,by omega,u ((compare k h s.left a (Nat.le_of_lt d)).2 d) g⟩
    rintro ⟨_,_,_,_,i,l,f,d,g⟩
    cases l
    cases f.unique b
    have d' := Nat.lt_of_lt_of_eq d z.symm
    exact ⟨_,_,_,_,i,rfl,a,d',v ((compare k h s.left a (Nat.le_of_lt d')).2 d') g⟩

theorem Hot.same (e : Link Eq x y) (s : Sol x.raw) : Hot m x ↔ Hot m y :=
  by
    have h := Hot.across (m := m) (n := m) stableEq e s (by rintro _ _ rfl; exact id)
      (by rintro _ _ rfl; exact id)
    exact ⟨h.1,h.2⟩

theorem Hot.shift (e : Link (Spread d) x y) (s : Sol x.raw) :
    (Hot (m+(d+d)) x → Hot m y) ∧ (Hot (m+(d+d)) y → Hot m x) :=
  Hot.across (spreadStable d) e s (fun _ _ h _ => by have := h.heights; omega)
    (fun _ _ h _ => by have := h.heights; omega)

end Events

end RangeH.Marks.Clock
