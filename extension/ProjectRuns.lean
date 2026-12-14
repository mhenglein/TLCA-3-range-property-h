import extension.BypassAgreement

/- Project a reduction through the head steps on both sides.
   The resulting reduction retains the same permission rule. -/
namespace RangeH.Marks.Clock
open Tm Frontier Guard

variable {g h : Rule} {a b f k t u x y z w : Tm} {n m i j : Nat}

theorem Turn.divide (e : Turn x t) (p : g.Divides x y) :
    ∃ u, Turn y u ∧ g.Path t u := by
  induction e generalizing y with
  | beta =>
    obtain ⟨_,_,_,_,eq,rfl,d,q⟩ := p
    cases eq
    obtain ⟨_,rfl,l⟩ := d.under
    exact ⟨_,.beta _ _,l.plug q⟩
  | more e _ i j =>
    obtain ⟨_,_,_,_,eq,rfl,d,q⟩ := p
    cases eq
    obtain ⟨_,_,rfl⟩ := e.source
    rcases d.casesApp with p|r
    · obtain ⟨_,h,l⟩ := i p
      obtain ⟨_,k,w⟩ := j ⟨_,_,_,_,rfl,rfl,l,q⟩
      exact ⟨_,.more h k,w⟩
    exact j ⟨_,_,_,_,rfl,rfl,r.cut e,q⟩

theorem Rule.Path.project (p : g.Path x y) (s : Sol x)
    (r : Complete n x t) (d : Complete m y u) : g.Path t u := by
  obtain ⟨r,stop⟩ := r
  induction r generalizing y m with
  | nil =>
    have eq := (Complete.project ⟨.nil _,stop⟩ s p.red d).2.1
    have := Nat.eq_zero_of_le_zero eq
    subst m
    obtain ⟨d,_⟩ := d
    cases d
    exact p
  | next e _ i =>
    obtain ⟨_,_,rfl⟩ := e.source
    rcases p.casesApp with r|r
    · obtain ⟨_,f,k⟩ := e.divide r
      obtain ⟨d,h⟩ := d
      cases d with
      | nil => exact (h _ f).elim
      | next b c =>
        cases f.unique b
        exact i k (s.fwd e.red) ⟨c,h⟩ stop
    exact i (r.cut e) (s.fwd e.red) d stop

theorem Complete.prepend (d : Complete m y u) (r : Turns n x y) :
    Complete (m+n) x u := by
  induction r with
  | nil => exact d
  | next h _ i => exact ⟨.next h (i d).1,(i d).2⟩

theorem Rule.Path.liftTurn (p : g.Path x t) (s : Sol x) (v : Turn t u) :
    ∃ z, Turn x z := by
  obtain ⟨_,_,a⟩ := completeExists s
  obtain ⟨_,_,b⟩ := completeExists ((s.fwd p.red).fwd v.red)
  have le := (a.project s p.red (b.prepend (.next v (.nil _)))).2.1
  obtain ⟨d,_⟩ := a
  cases d with
  | nil => omega
  | next h => exact ⟨_,h⟩

/-- A prefix of root events at either target can be ignored when
    proving agreement. Projection to the end of the runs retains
    both permissions. -/
theorem finishRuns (l : Approx x y) (p : g.Path x t) (q : h.Path y u)
    (a : Turns i t z) (b : Turns j u w) (r : Approx w z)
    (k : g.Bypass) (d : h.Bypass) : Sync x y ∧ Sync w z := by
  by_cases s : Sol x
  · obtain ⟨_,_,px⟩ := completeExists s
    obtain ⟨_,py,l',f⟩ := px.matching l s
    have live := l.sol s
    obtain ⟨_,_,pw⟩ := completeExists ((live.fwd q.red).fwd b.red)
    obtain ⟨_,pz,r',v⟩ := pw.matching r ((live.fwd q.red).fwd b.red)
    have i := p.project s px (pz.prepend a)
    have j := q.project live py (pw.prepend b)
    obtain ⟨e,h⟩ := Rule.bypassAgree l' i j r' k d
    exact ⟨f e,v h⟩
  have e : ¬ Sol z := fun h => s (h.back (p.red.trans a.red))
  have v : ¬ Sol w := fun h => e (r.sol h)
  exact ⟨⟨0,.erase s (fun _ h => v (h.fwd (q.red.trans b.red)))⟩,
    0,.erase v (fun _ => e)⟩

end RangeH.Marks.Clock
