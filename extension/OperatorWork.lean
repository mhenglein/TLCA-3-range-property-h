import extension.ErasingMoves

/- Distinguish the cost of finding the operator's leading lambda
   from the cost of using it. A high cost on just the latter can
   be skipped when the exposed binder is unused. -/
namespace RangeH.Marks.Clock
open L Frontier

def Uses (t : Tm) : Prop :=
  ∃ f a n b, t = .ap f a ∧ Turns n f (.lam b) ∧ ∀ u, b ≠ wk u

def Inner (t : Tm) : Prop := ∃ f a g, t = .ap f a ∧ Turn f g

namespace Events
variable {r p : Rank} {x y a b f g : L} {m n i k : Nat} {rs ps : List Rank}

def Hot (m : Nat) (x : L) : Prop :=
  ∃ p f a rs i, x = ap p f a ∧ Run f rs ∧ i < rs.length ∧ m ≤ height (score f i)

theorem Hot.inner (h : Hot m x) : Inner x.raw := by
  obtain ⟨_,_,_,rs,_,rfl,e,l,_⟩ := h
  cases e with
  | stop => cases l
  | next p => exact ⟨_,_,_,rfl,p.turn⟩

private theorem underLeft (e : Pop x r y) (l : height r < m)
    (c : L → L) (k : ∀ ⦃x r y⦄, Head x r y → Head (c x) r (c y)) :
    Relation.TransGen (Skip m) (c y) (c x) := by
  induction e generalizing c with
  | beta => exact .single (.direct (.head (k (.beta ..)) l))
  | more h w i j =>
    have a := Nat.lt_trans (Nat.lt_of_lt_of_le h.bounds.2.1 (w.bounds.2.2 _ _ _ rfl)) l
    exact (j l c k).trans (i a (fun z => c (ap _ z _)) (fun _ _ _ e => k (.left e)))

theorem bypassUnused (e : Pop x r y) (s : Sol x.raw)
    (cold : ¬ Hot m x) (v : ¬ Uses x.raw) : Relation.TransGen (Skip m) y x := by
  induction e with
  | beta p r c b a =>
    by_cases h : ∃ t, b.raw = wk t
    · obtain ⟨_,h⟩ := h
      exact Skip.discard h
    exact (v ⟨_,_,_,_,rfl,.nil _,fun _ d => h ⟨_,d⟩⟩).elim
  | @more f r g p a q u h _ _ j =>
    have l : height r < m := by
      obtain ⟨_,w⟩ := runExists (s.left.fwd h.red)
      apply Nat.lt_of_not_ge
      intro z
      exact cold ⟨_,_,_,_,0,rfl,.next h w,by simp,by rwa [here h]⟩
    refine (j (s.fwd h.red.apL) ?_ ?_).trans (underLeft h l (fun z => ap p z a)
      (fun _ _ _ w => .left w))
    · rintro ⟨_,_,_,_,i,a,w,d,g⟩
      cases a
      exact cold ⟨_,_,_,_,i+1,rfl,.next h w,Nat.succ_lt_succ d,by rwa [later h]⟩
    rintro ⟨_,_,_,_,eq,w,d⟩
    cases eq
    exact v ⟨_,_,_,_,rfl,.next h.turn w,d⟩

def AccessibleAt (m : Nat) (x : L) (i : Nat) : Prop :=
  x = state x i ∨ Relation.TransGen (Skip m) (state x i) x

theorem AccessibleAt.extend (h : AccessibleAt m x i)
    (w : Relation.TransGen (Skip m) (state x k) (state x i)) : AccessibleAt m x k := by
  rcases h with eq|g
  · rw [← eq] at w
    exact .inr w
  exact .inr (w.trans g)

theorem chooseUse (h : Run x rs) (s : Sol x.raw) (m : Nat) :
    Choice m rs.length x (fun i => i ≤ rs.length ∧ AccessibleAt m x i)
      (fun i => ¬ IdentityCall (state x i).raw ∧ (Uses (state x i).raw ∨ Hot m (state x i))) := by
  let pick := fun i => ¬ IdentityCall (state x i).raw ∧ (Uses (state x i).raw ∨ Hot m (state x i))
  have aux (j i : Nat) (d : i ≤ rs.length) (size : rs.length ≤ j + i)
      (e : AccessibleAt m x i) :
      Choice m rs.length x (fun i => i ≤ rs.length ∧ AccessibleAt m x i) pick := by
    induction j generalizing i with
    | zero => have : i = rs.length := by omega
              subst i; exact .inl ⟨d,e⟩
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le d with l|rfl
      · obtain ⟨_,p⟩ := get h l
        have next (w : Relation.TransGen (Skip m) (state x (i+1)) (state x i)) :=
          ih (i+1) l (by omega) (e.extend w)
        by_cases b : height (score x i) < m
        · apply next
          rw [add,after p,state]
          exact skipHops (hops (p.path b))
        by_cases a : IdentityCall (state x i).raw
        · obtain ⟨ps,v,g⟩ := tail h d
          obtain ⟨k,t,u,r⟩ := jump (m := m) v (i := 0) (by omega) (.inl rfl) a
          apply ih (i+k) (by omega) (by omega)
          rcases r with z|z
          · unfold AccessibleAt; rw [add,← z]; exact e
          exact e.extend (by rw [add]; exact skipHops z)
        by_cases z : Uses (state x i).raw ∨ Hot m (state x i)
        · exact .inr ⟨_,l,Nat.le_of_not_gt b,⟨d,e⟩,a,z⟩
        apply next
        rw [add,after p,state]
        exact bypassUnused p (s.fwd (located h d)) (fun q => z (.inr q)) (fun q => z (.inl q))
      exact .inl ⟨d,e⟩
  exact aux rs.length 0 (Nat.zero_le _) (by omega) (.inl rfl)

end Events

end RangeH.Marks.Clock
