import extension.RedexLadder

/- The lengths of complete root runs decrease under reduction. When
   there is no loss, the outer application has not been contracted. -/
namespace RangeH.Marks.Clock
open Frontier

variable {a b c x y t u : Tm} {m n i j : Nat}

def Complete (m : Nat) (t u : Tm) := Turns m t u ∧ ∀ v, ¬ Turn u v

def Separate (R : Tm → Tm → Prop) (a b : Tm) :=
  ∀ ⦃f x⦄, a = .ap f x → ∃ g y, b = .ap g y ∧ R f g ∧ R x y

theorem Turn.unique (p : Turn t x) (q : Turn t y) : x = y := by
  induction p generalizing y with
  | beta =>
    cases q with
    | beta => rfl
    | more g => cases g
  | more h _ i j =>
    cases q with
    | beta => cases h
    | more l r =>
      cases i l
      exact j r

theorem Turn.label (p : Turn t x) (a : L) (e : a.raw = t) :
    ∃ r b, Pop a r b ∧ b.raw = x := by
  induction p generalizing a with
  | beta =>
    cases a with
    | v | lam => cases e
    | ap p f x =>
      cases f with
      | v | ap => cases e
      | lam r c b =>
        cases e
        exact ⟨_,_,.beta _ _ _ _ _,rawFire _ _ _ _ _⟩
  | more _ _ i j =>
    cases a with
    | v | lam => cases e
    | ap p f x =>
      cases e
      obtain ⟨_,g,h,rfl⟩ := i f rfl
      obtain ⟨_,_,k,rfl⟩ := j (.ap p g x) rfl
      exact ⟨_,_,.more h k,rfl⟩

theorem Turn.matching (p : Turn t x) (l : Approx t u) (s : Sol t) :
    ∃ y, Turn u y ∧ Approx x y ∧ (Sync x y → Sync t u) := by
  obtain ⟨r,z,h,rfl⟩ := p.label (mark t) (rawMark _)
  have a : Sol (mark t).raw := by simpa only [rawMark]
  obtain ⟨_,w,k,rfl,g⟩ := Link.pop stableEq (linkMark l) a h
  have e := Prefix.undo (linkMark l) a
    (.next h (Nat.lt_succ_self _) (.nil _)) (.next k (Nat.lt_succ_self _) (.nil _))
  exact ⟨_,by simpa only [rawMark] using k.turn,g.raw,by simpa only [rawMark] using e⟩

theorem Turns.red (h : Turns i t u) : Red t u := by
  induction h with
  | nil => exact .refl _
  | next h _ i => exact h.red.trans i

theorem Complete.unique (p : Complete m t x) (q : Complete n t y) :
    m = n ∧ x = y := by
  obtain ⟨p,a⟩ := p
  obtain ⟨q,b⟩ := q
  induction p generalizing n with
  | nil =>
    cases q with
    | nil => exact ⟨rfl,rfl⟩
    | next h => exact (a _ h).elim
  | next h _ i =>
    cases q with
    | nil => exact (b _ h).elim
    | next g k =>
      cases h.unique g
      obtain ⟨rfl,rfl⟩ := i a k
      exact ⟨rfl,rfl⟩

private theorem runComplete {t : L} {rs} (p : Run t rs) :
    ∃ u, Complete rs.length t.raw u := by
  induction p with
  | @stop t d =>
    refine ⟨_,.nil _,?_⟩
    intro _ h
    obtain ⟨_,_,k,_⟩ := h.label t rfl
    exact d.noPop k
  | next d _ ih =>
    obtain ⟨_,g,k⟩ := ih
    exact ⟨_,.next d.turn g,k⟩

theorem completeExists (s : Sol t) : ∃ n u, Complete n t u := by
  have a : Sol (mark t).raw := by simpa only [rawMark]
  obtain ⟨_,p⟩ := runExists a
  exact ⟨_,by simpa only [rawMark] using runComplete p⟩

private theorem stopped {a : L} (s : Sol a.raw)
    (d : ∀ v, ¬ Turn a.raw v) : Stop a := by
  obtain ⟨_,p⟩ := runExists s
  cases p with
  | stop h => exact h
  | next h => exact (d _ h.turn).elim

theorem Complete.matching (p : Complete m t x) (l : Approx t u) (s : Sol t) :
    ∃ y, Complete m u y ∧ Approx x y ∧ (Sync x y → Sync t u) := by
  obtain ⟨p,d⟩ := p
  induction p generalizing u with
  | @nil t =>
    have a : Sol (mark t).raw := by simpa only [rawMark]
    have g := Link.stop stableEq (linkMark l) a (stopped a (by simpa only [rawMark]))
    refine ⟨_,⟨.nil _,?_⟩,l,id⟩
    intro _ h
    obtain ⟨_,_,k,_⟩ := h.label (mark u) (rawMark _)
    exact g.noPop k
  | next h _ i =>
    obtain ⟨_,e,j,g⟩ := h.matching l s
    obtain ⟨_,⟨k,b⟩,m,n⟩ := i j (s.fwd h.red) d
    exact ⟨_,⟨.next e k,b⟩,m,fun a => g (n a)⟩

theorem Complete.transport (p : Complete m t x) (q : Complete n u y)
    (l : Approx t u) (s : Sol t) :
    m = n ∧ Approx x y ∧ (Sync x y → Sync t u) := by
  obtain ⟨_,d,g,h⟩ := p.matching l s
  obtain ⟨rfl,rfl⟩ := d.unique q
  exact ⟨rfl,g,h⟩


private theorem separateRaw {a b : L} (h : Split i a b) :
    Separate Red a.raw b.raw := by
  intro f x e
  cases a with
  | v | lam => cases e
  | ap =>
    cases e
    obtain ⟨_,_,rfl,g,k⟩ := h.2 rfl
    exact ⟨_,_,rfl,g.raw,k.raw⟩

private theorem projectFlow {a b : L} (p : Complete m t x)
    (s : Sol t) (q : Flow i a b) (e : a.raw = t) :
    ∃ n y, Complete n b.raw y ∧ Red x y ∧ n ≤ m ∧ (m = n → Separate Red t b.raw) := by
  obtain ⟨p,h⟩ := p
  induction p generalizing a b with
  | nil =>
    cases e
    have d := stopped s h
    refine ⟨_,_,⟨.nil _,?_⟩,q.raw,Nat.le_refl _,fun _ => separateRaw (q.splitStop d)⟩
    intro _ r
    obtain ⟨_,_,k,_⟩ := r.label b rfl
    exact (d.flow q).noPop k
  | next p _ ih =>
    cases e
    obtain ⟨_,_,d,rfl⟩ := p.label a rfl
    rcases q.project d with ⟨_,l⟩|⟨_,k,l,g⟩
    · obtain ⟨_,_,u,v,m,_⟩ := ih (s.fwd p.red) l rfl h
      exact ⟨_,_,u,v,by omega,by intro; omega⟩
    obtain ⟨_,_,⟨u,c⟩,v,m,_⟩ := ih (s.fwd p.red) l rfl h
    exact ⟨_,_,⟨.next k.turn u,c⟩,v,by omega,fun _ => separateRaw ⟨q,g⟩⟩

theorem Complete.project (p : Complete m t x) (s : Sol t) (q : Red t u)
    (k : Complete n u y) :
    Red x y ∧ n ≤ m ∧ (m = n → Separate Red t u) := by
  obtain ⟨_,_,e,rfl⟩ := Flow.label q (mark t) (rawMark _)
  obtain ⟨_,_,d,r⟩ := projectFlow p s e (rawMark _)
  obtain ⟨rfl,rfl⟩ := d.unique k
  exact r

end RangeH.Marks.Clock
