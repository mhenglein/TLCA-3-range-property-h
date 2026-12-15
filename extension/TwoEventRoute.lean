import extension.TwoEventProjection

/- Descend the actual labelled fork, retaining both endpoints.
   As in ForkRuns, failure of any of four conclusions propagates
   to a child after matched turns. -/
namespace RangeH.Marks.Clock.TwoEvent.History
open Frontier

variable {R : Word → Word → Prop} {P Q : List Word} {x y a b : L}
  {m : Nat} {c : Aim}

/-- Starting at a labelled term, only descend to a child or
    perform one exposed root event below the given bound. -/
inductive Visit (m : Nat) (x : L) : L → Prop where
  | here : Visit m x x
  | pop {t u p} : Visit m x t → Pop t p u → Operand.fuel p < m → Visit m x u
  | left {p f a} : Visit m x (.ap p f a) → Visit m x f
  | right {p f a} : Visit m x (.ap p f a) → Visit m x a
  | under {p b} : Visit m x (.lam p b) → Visit m x b

theorem Start.visit {n} (r : Start m n x y) {t} (h : Visit m t x) : Visit m t y := by
  induction r with
  | nil => exact h
  | next k l _ i => exact i (.pop h k l)

private theorem children {z : L} {u v d t : Tm} (atX : Visit m z x) (l : Match Eq x y) (s : Sol x.raw)
    (i : Inside u x.raw) (j : Inside v y.raw) (k : Inside d a.raw) (o : Inside t b.raw)
    (a' : Divide P x a) (b' : Divide Q y b) (r : Match R b a)
    (h : ∀ f g a b, Operand.Move m f x → Visit m z f → Inside u f.raw → Inside v g.raw →
      Inside d a.raw → Inside t b.raw → Match Eq f g → Trip P f a → Trip Q g b →
      Match R b a → c.agrees f.raw g.raw a.raw b.raw) : c.agrees x.raw y.raw a.raw b.raw := by
  have sb := (l.raw.sol s).fwd b'.1.raw
  cases l with
  | erase e => exact (e s).elim
  | var =>
    rw [a'.1.var,b'.1.var]
    cases c with
    | equal => exact H.refl _
    | source | target => exact Sync.refl _
    | interval =>
      intro _ l _
      cases l with
      | erase d => exact (d (.var _ _)).elim
      | var => exact .refl _
  | abs _ z =>
    obtain ⟨_,rfl,g⟩ := a'.1.abs
    obtain ⟨_,rfl,t⟩ := b'.1.abs
    cases r with
    | erase l => exact (l sb).elim
    | abs _ e =>
      exact Aim.abs sb (h _ _ _ _ (.under ..) (.under atX) i.under j.under k.under o.under z g t e) z.raw e.raw
  | app _ z w =>
    obtain ⟨_,_,rfl,f,d⟩ := a'.2 rfl
    obtain ⟨_,_,rfl,g,t⟩ := b'.2 rfl
    cases r with
    | erase e => exact (e sb).elim
    | app _ e b =>
      exact Aim.app sb (h _ _ _ _ (.left ..) (.left atX) i.left j.left k.left o.left z f g e) z.raw e.raw
        (h _ _ _ _ (.right ..) (.right atX) i.right j.right k.right o.right w d t b) w.raw b.raw

def Excursion (c : Aim) (R : Word → Word → Prop) (P Q : List Word) (m : Nat)
    (u v d t : Tm) :=
  ∃ x y a b, Inside u x.raw ∧ Inside v y.raw ∧ Inside d a.raw ∧ Inside t b.raw ∧
    Match Eq x y ∧ Trip P x a ∧ Trip Q y b ∧ Match R b a ∧
    (¬ c.agrees x.raw y.raw a.raw b.raw) ∧ Sol x.raw ∧
    ∃ rs ps qs h, Tape x rs ∧ Tape y rs ∧ Tape b ps ∧ Tape a qs ∧
      Pairs R ps qs ∧ Delete Q rs ps ∧ Delete P rs qs ∧
      h ∈ rs ∧ Between (Edge ps qs) P Q h ∧ m ≤ Operand.fuel h

def Find (c : Aim) (R : Word → Word → Prop) (P Q : List Word)
    (F : L → L → L → L → Prop) (m : Nat) (src : L) (u v d t : Tm) :=
  ∃ x y a b, Inside u x.raw ∧ Inside v y.raw ∧ Inside d a.raw ∧ Inside t b.raw ∧
    Match Eq x y ∧ Trip P x a ∧ Trip Q y b ∧ Match R b a ∧
    (¬ c.agrees x.raw y.raw a.raw b.raw) ∧ Sol x.raw ∧ Visit m src x ∧ F x y a b

theorem descent (F : L → L → L → L → Prop) (m : Nat)
    (test : ∀ ⦃x y a b⦄, Match Eq x y → Sol x.raw → Trip P x a → Trip Q y b → Match R b a →
      F x y a b ∨ ∃ u v t z i j, Start m i x u ∧ Start m i y v ∧ Start m j a t ∧ Start m j b z ∧
        Divide P u t ∧ Divide Q v z ∧ Match Eq u v ∧ Match R z t)
    (l : Match Eq x y) (p : Trip P x a) (q : Trip Q y b) (r : Match R b a)
    (bad : ¬ c.agrees x.raw y.raw a.raw b.raw) :
    Find c R P Q F m x x.raw y.raw a.raw b.raw := by
  have aux (f : L) (e : Acc (Relation.TransGen (Operand.Move m)) f) :
      ∀ (g d z : L), Visit m x f → Inside x.raw f.raw → Inside y.raw g.raw →
        Inside a.raw d.raw → Inside b.raw z.raw → Match Eq f g → Trip P f d → Trip Q g z →
        Match R z d → (¬ c.agrees f.raw g.raw d.raw z.raw) →
        Find c R P Q F m x x.raw y.raw a.raw b.raw := by
    induction e with
    | intro f _ ih =>
      intro g d z atF i j k o l p q r bad
      have s := Aim.live p.raw q.raw r.raw bad
      have sb := (l.raw.sol s).fwd q.raw
      rcases test l s p q r with h | ⟨_,_,_,_,_,_,a',b',d',z',m₁,m₂,n₁,n₂⟩
      · exact ⟨_,_,_,_,i,j,k,o,l,p,q,r,bad,s,atF,h⟩
      apply Classical.byContradiction
      intro no
      apply bad
      refine Aim.undo l.raw s a'.turns b'.turns r.raw sb d'.turns z'.turns ?_
      apply children (m := m) (a'.visit atF) n₁ (s.fwd a'.turns.red) (a'.turns.inside i)
        (b'.turns.inside j) (d'.turns.inside k) (z'.turns.inside o) m₁ m₂ n₂
      intro f' g' d' z' mv visit i' j' k' o' l' p' q' r'
      apply Classical.byContradiction
      intro ne
      apply no
      refine ih f' ?_ _ _ _ visit i' j' k' o' l' p' q' r' ne
      rcases a'.path with eq|path
      · rw [eq]; exact .single mv
      exact (Relation.TransGen.single mv).trans path
  exact aux _ (Acc.transGen (Operand.safe m x)) y a b .here
    (.refl _) (.refl _) (.refl _) (.refl _) l p q r bad

theorem excursion (w : ClosedUnder R) (l : Match Eq x y)
    (p : Trip P x a) (q : Trip Q y b) (r : Match R b a)
    (bad : ¬ c.agrees x.raw y.raw a.raw b.raw) (m : Nat) :
    Excursion c R P Q m x.raw y.raw a.raw b.raw := by
  obtain ⟨_,_,_,_,i,j,k,o,l,p,q,r,bad,s,_,h⟩ := descent (fun x y a b =>
    ∃ rs ps qs h, Tape x rs ∧ Tape y rs ∧ Tape b ps ∧ Tape a qs ∧
      Pairs R ps qs ∧ Delete Q rs ps ∧ Delete P rs qs ∧
      h ∈ rs ∧ Between (Edge ps qs) P Q h ∧ m ≤ Operand.fuel h) m
    (fun _ _ _ _ d s e f g => cuts w d s e f g m) l p q r bad
  exact ⟨_,_,_,_,i,j,k,o,l,p,q,r,bad,s,h⟩

/-- The least relation closed under the history operations and
    admitting the given match. Different invariants may be combined
    on the very same edges. -/
def Forced (b a : L) (p q : Word) :=
  ∀ R, ClosedUnder R → Match R b a → R p q

theorem forcedClosed (b a : L) : ClosedUnder (Forced b a) :=
  ⟨fun _ s _ => s.empty,fun h k _ s t => s.append (h _ s t) (k _ s t),
    fun h c _ s t => s.bracket (h _ s t) c⟩

private theorem matchTop (e : Approx b.raw a.raw) : Match (fun _ _ => True) b a := by
  generalize h : b.raw = u at e
  generalize k : a.raw = v at e
  induction e generalizing b a with
  | erase e => exact .erase (h.symm ▸ e)
  | var => cases b <;> cases h <;> cases a <;> cases k; exact .var _ trivial
  | app _ _ i j =>
    cases b <;> cases h <;> cases a <;> cases k
    exact .app trivial (i rfl rfl) (j rfl rfl)
  | abs _ i =>
    cases b <;> cases h <;> cases a <;> cases k
    exact .abs trivial (i rfl rfl)

theorem forcedMatch (e : Approx b.raw a.raw) : Match (Forced b a) b a := by
  have aux {x y : L} (t : Match (fun _ _ => True) x y)
      (h : ∀ R, ClosedUnder R → Match R b a → Match R x y) : Match (Forced b a) x y := by
    induction t with
    | erase e => exact .erase e
    | @var p q i =>
      by_cases s : Sol (L.v p i).raw
      · refine .var _ ?_
        intro R w k
        cases h R w k with
        | var _ e => exact e
        | erase d => exact (d s).elim
      exact .erase s
    | @abs p q x y _ _ i =>
      by_cases s : Sol (L.lam p x).raw
      · refine .abs ?_ (i ?_) <;> intro R w k <;> cases h R w k with
        | abs l m => assumption
        | erase d => exact (d s).elim
      exact .erase s
    | @app p q f g x y _ _ _ i j =>
      by_cases s : Sol (L.ap p f x).raw
      · refine .app ?_ (i ?_) (j ?_) <;> intro R w k <;> cases h R w k with
        | app l m n => assumption
        | erase d => exact (d s).elim
      exact .erase s
  exact aux (matchTop e) (fun _ _ h => h)

def name (n : Nat) : Tm → L
  | .v i => .v (base [n+4]) i
  | .lam b => .lam (base [n+4]) (name (2*n+1) b)
  | .ap f x => .ap (base [n+4]) (name (2*n+1) f) (name (2*n+2) x)

@[simp] theorem name.raw (n t) : (name n t).raw = t := by
  induction t generalizing n with
  | v => rfl
  | lam b i => exact congrArg Tm.lam (i _)
  | ap f x i j => exact (congrArg (fun t => Tm.ap t (name (2*n+2) x).raw) (i _)).trans (congrArg (Tm.ap f) (j _))

theorem name.matching {s t} (l : Approx s t) (n) : Match Eq (name n s) (name n t) := by
  induction l generalizing n with
  | var => exact .var _ rfl
  | abs _ i => exact .abs rfl (i _)
  | app _ _ i j => exact .app rfl (i _) (j _)
  | erase e => exact .erase (by simpa)

def Obstruction (s l r : Tm) :=
  ∃ P Q a b, Trip P (name 0 s) a ∧ Trip Q (name 0 s) b ∧
    a.raw = r ∧ b.raw = l ∧ Match (Forced b a) b a ∧
    ∀ m, Excursion .interval (Forced b a) P Q m s s r l

theorem interval {s l z r : Tm} (p : Red s r) (q : Red s l)
    (i : Approx l z) (j : Approx z r) (ne : ¬ H l z) : Obstruction s l r := by
  obtain ⟨P,a,g,e⟩ := Trip.label p (name 0 s) (name.raw ..)
  obtain ⟨Q,b,h,d⟩ := Trip.label q (name 0 s) (name.raw ..)
  have f : Approx b.raw a.raw := by rw [d,e]; exact approxTrans i j
  have k : ¬ Aim.interval.agrees (name 0 s).raw (name 0 s).raw a.raw b.raw := by
    rw [d,e]; exact fun t => ne (t z i j)
  refine ⟨_,_,_,_,g,h,e,d,forcedMatch f,fun m => ?_⟩
  have t := excursion (forcedClosed b a) (name.matching (.refl false s) 0)
    g h (forcedMatch f) k m
  rwa [name.raw,d,e] at t

open FixedOperator Tm

theorem original {a b z l r : Tm} {forward : Bool}
    (h : if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a))
    (p : Red a l) (q : Red b r) (i : Approx l z) (j : Approx z r)
    (bad : ¬ H (ap D a) (ap D z)) :
    Obstruction (if forward then ap D a else ap D b) (ap D l) (ap D r) := by
  have ne : ¬ H (ap D l) (ap D z) := fun e => bad (p.apR.eqH.trans e)
  have il : Approx (ap D l) (ap D z) := .app (.refl _ _) i
  have jr : Approx (ap D z) (ap D r) := .app (.refl _ _) j
  cases forward with
  | true => exact interval (h.red.trans q.apR) p.apR il jr ne
  | false => exact interval q.apR (h.red.trans p.apR) il jr ne

/-- A uniform bound needs only hold in the directed interval between
    the two finite sets of possible deletions. -/
theorem counted (w : ClosedUnder R) (l : Match Eq x y)
    (p : Trip P x a) (q : Trip Q y b) (r : Match R b a)
    (cap : ∀ h, Between R P Q h → Operand.fuel h < m) (c : Aim) :
    c.agrees x.raw y.raw a.raw b.raw := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ps,qs,h,_,_,_,_,e,_,_,_,⟨⟨p,g,t⟩,⟨q,d,u⟩⟩,k⟩ :=
    excursion w l p q r bad m
  have lift {f g} (s : Path (Edge ps qs) f g) : Path R f g := by
    induction s with
    | refl => exact .refl
    | head l _ i => exact .head (e.edges.2 _ _ l) i
  exact Nat.not_lt_of_ge k (cap h ⟨⟨_,g,lift t⟩,⟨_,d,lift u⟩⟩)

theorem bounded (w : ClosedUnder R) (l : Match Eq x y)
    (p : Trip P x a) (q : Trip Q y b) (r : Match R b a)
    (cap : ∀ h, Between R P Q h → h.length < m) (c : Aim) :
    c.agrees x.raw y.raw a.raw b.raw :=
  counted w l p q r (fun h i => Nat.lt_of_le_of_lt (Operand.size h) (cap h i)) c

def cost (f : Nat → Nat) (h : Word) := (h.map f).sum

def Weights (f g : Nat → Nat) (p q : Word) :=
  cost f p ≤ cost f q ∧ cost g q ≤ cost g p

theorem weightClosed (f g) : ClosedUnder (Weights f g) := by
  refine ⟨⟨Nat.le_refl _,Nat.le_refl _⟩,?_,?_⟩
  · intro a b x y h k
    simp [Weights,cost] at *
    exact ⟨Nat.add_le_add h.1 k.1,Nat.add_le_add h.2 k.2⟩
  intro p q h c
  simp [Weights,cost,tick] at *
  exact h

private theorem price {f g : Nat → Nat} (pos : 1 ≤ f 2 + g 2) (h : Word) :
    Operand.fuel h ≤ cost f h + cost g h := by
  induction h with
  | nil => simp [Operand.fuel]
  | cons i h ih =>
    by_cases e : i = 2
    · subst i; simp [Operand.fuel,cost] at *; omega
    simp [Operand.fuel,cost,e] at *; omega

private theorem pathCost {f g p q} (h : Path (Weights f g) p q) : Weights f g p q := by
  induction h with
  | refl => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | head h _ k => exact ⟨Nat.le_trans h.1 k.1,Nat.le_trans k.2 h.2⟩

theorem chargeCap {f g : Nat → Nat} (pos : 1 ≤ f 2 + g 2) (P Q : List Word) :
    ∃ m, ∀ h, Between (Weights f g) P Q h → Operand.fuel h < m := by
  refine ⟨(Q.map (cost f)).sum + (P.map (cost g)).sum + 1,?_⟩
  rintro h ⟨⟨u,d,t⟩,⟨v,e,w⟩⟩
  have aux (f : Nat → Nat) {a A} (h : a ∈ A) : cost f a ≤ (List.map (cost f) A).sum := by
    induction A with
    | nil => cases h
    | cons b l i =>
      simp only [List.map,List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      have := i h
      omega
  exact Nat.lt_succ_of_le (Nat.le_trans (price pos h) (Nat.add_le_add
    (Nat.le_trans (pathCost w).1 (aux f e)) (Nat.le_trans (pathCost t).2 (aux g d))))

/-- A finite certificate. Only the left operand bracket
    needs a positive weight in at least one direction. -/
theorem charged {f g : Nat → Nat} (pos : 1 ≤ f 2 + g 2)
    (l : Match Eq x y) (p : Trip P x a) (q : Trip Q y b)
    (r : Match (Weights f g) b a) (c : Aim) : c.agrees x.raw y.raw a.raw b.raw := by
  obtain ⟨_,cap⟩ := chargeCap pos P Q
  exact counted (weightClosed f g) l p q r cap c

theorem weighted {f g : Nat → Nat} (pos : ∀ i, 1 ≤ f i + g i)
    (l : Match Eq x y) (p : Trip P x a) (q : Trip Q y b)
    (r : Match (Weights f g) b a) (c : Aim) : c.agrees x.raw y.raw a.raw b.raw :=
  charged (pos 2) l p q r c

end RangeH.Marks.Clock.TwoEvent.History
