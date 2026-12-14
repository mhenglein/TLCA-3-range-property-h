import extension.RedexPath

/- Trace survivors by their original names. Addresses run from the
   root down. False denotes the body or the operator, true the operand. -/
namespace RangeH.Marks.Clock
namespace Colour
open RangeH.Marks.Clock.Colour.Tree Frontier

variable {α : Type} {x y u v : Tree α} {a b c d : Tm}
  {i j : α} {p : List Bool} {P Q : α → Prop} {E : α → α → Prop}

theorem rawRename (x : Tree α) (s) : (rename s x).raw = ren s x.raw := by
  induction x generalizing s <;> simp_all [Tree.raw,rename,ren]

theorem rawSubst (x : Tree α) (s) :
    (subst s x).raw = sub (fun i => (s i).raw) x.raw := by
  have sh (s : Nat → Tree α) :
      (fun i => (shift s i).raw) = up (fun i => (s i).raw) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact rawRename _ _
  induction x generalizing s <;> simp_all [Tree.raw,subst,sub]

@[simp] theorem rawInsert (x y : Tree α) :
    (insert x y).raw = inst x.raw y.raw := by
  rw [insert,rawSubst,inst]
  congr 1
  funext i
  cases i <;> rfl

theorem Step.raw (h : Step P x y) : Par x.raw y.raw := by
  induction h with
  | var => exact .var _
  | abs _ i => exact .lam i
  | app _ _ i j => exact .ap i j
  | keep _ _ i j => exact .ap (.lam i) j
  | fire _ _ _ i j | new _ _ i j => rw [rawInsert]; exact .beta i j

theorem Steps.raw (h : Steps P x y) : Red x.raw y.raw := by
  induction h with
  | refl => exact .refl _
  | step h _ i => exact .step h.raw i

private theorem stepLabel (h : Par a b) (x : Tree α) (e : x.raw = a) :
    ∃ y, Step (fun _ => True) x y ∧ y.raw = b := by
  induction h generalizing x with
  | var => cases x <;> cases e; exact ⟨_,.var _,rfl⟩
  | lam _ ih =>
    cases x <;> cases e
    obtain ⟨_,g,rfl⟩ := ih _ rfl
    exact ⟨_,.abs g,rfl⟩
  | ap h _ i j =>
    cases x <;> cases e
    · obtain ⟨_,p,rfl⟩ := i _ rfl
      obtain ⟨_,q,rfl⟩ := j _ rfl
      exact ⟨_,.app p q,rfl⟩
    obtain ⟨_,p,rfl⟩ := i (.abs _) rfl
    obtain ⟨_,q,rfl⟩ := j _ rfl
    cases p with | abs p => exact ⟨_,.keep p q,rfl⟩
  | beta _ _ i j =>
    cases x with
    | old =>
      cases e
      obtain ⟨_,p,rfl⟩ := i _ rfl
      obtain ⟨_,q,rfl⟩ := j _ rfl
      exact ⟨_,.fire trivial p q,rawInsert ..⟩
    | app f a =>
      cases f <;> cases e
      obtain ⟨_,p,rfl⟩ := i _ rfl
      obtain ⟨_,q,rfl⟩ := j _ rfl
      exact ⟨_,.new p q,rawInsert ..⟩
    | _ => cases e

/-- Any reduction can be decorated. Each occurrence of the fire rule
    records which name is used. -/
theorem labelSteps (h : Red a b) (x : Tree α) (e : x.raw = a) :
    ∃ y, Steps (fun _ => True) x y ∧ y.raw = b := by
  induction h generalizing x with
  | refl => exact ⟨_,.refl _,e⟩
  | step p _ i =>
    obtain ⟨_,g,k⟩ := stepLabel p x e
    obtain ⟨_,l,r⟩ := i _ k
    exact ⟨_,.step g l,r⟩

inductive Site : Tree α → List Bool → α → Prop where
  | root {k b₀ a₀} : Sol (old k b₀ a₀).raw → Site (old k b₀ a₀) [] k
  | under {b₀ p₀ i₀} : Sol (abs b₀).raw → Site b₀ p₀ i₀ → Site (abs b₀) (false :: p₀) i₀
  | left {f a₀ p₀ i₀} : Sol (app f a₀).raw → Site f p₀ i₀ → Site (app f a₀) (false :: p₀) i₀
  | right {f a₀ p₀ i₀} : Sol (app f a₀).raw → Site a₀ p₀ i₀ → Site (app f a₀) (true :: p₀) i₀
  | fn {k b₀ a₀ p₀ i₀} : Sol (old k b₀ a₀).raw → Site (abs b₀) p₀ i₀ → Site (old k b₀ a₀) (false :: p₀) i₀
  | arg {k b₀ a₀ p₀ i₀} : Sol (old k b₀ a₀).raw → Site a₀ p₀ i₀ → Site (old k b₀ a₀) (true :: p₀) i₀

/-- Edges run from a surviving occurrence in the smaller result
    to its counterpart in the larger result. -/
def Edge (v u : Tree α) (i j : α) := ∃ p, Site v p i ∧ Site u p j

theorem Site.live (h : Site x p i) : Sol x.raw := by cases h <;> assumption

theorem Match.edge {s} (h : Match s E x y) (e : Edge x y i j) : E i j := by
  obtain ⟨p,a,b⟩ := e
  induction h generalizing p with
  | erase h => exact (h a.live).elim
  | var => cases a
  | abs _ k =>
    cases a with | under _ a => cases b with | under _ b => exact k _ a b
  | app _ _ l r =>
    cases a with
    | left _ a => cases b with | left _ b => exact l _ a b
    | right _ a => cases b with | right _ b => exact r _ a b
  | old k _ _ l r =>
    cases a with
    | root => cases b; exact k
    | fn _ a =>
      cases b with | fn _ b =>
      cases a with | under _ a => cases b with | under _ b => exact l _ a b
    | arg _ a => cases b with | arg _ b => exact r _ a b
  | left _ _ _ l r =>
    cases a with
    | root => cases b
    | fn _ a =>
      cases b with | left _ b =>
      cases a with | under _ a => cases b with | under _ b => exact l _ a b
    | arg _ a => cases b with | right _ b => exact r _ a b
  | right _ _ _ l r =>
    cases a with
    | left _ a =>
      cases b with | fn _ b =>
      cases a with | under _ a => cases b with | under _ b => exact l _ a b
    | right _ a => cases b with | arg _ b => exact r _ a b

theorem matchOfEdges (h : Approx x.raw y.raw)
    (edges : ∀ i j, Edge x y i j → E i j) : Match false E x y := by
  generalize e : x.raw = a at h
  generalize g : y.raw = b at h
  induction h generalizing x y with
  | erase d => exact .erase (e.symm ▸ d)
  | var => cases x <;> cases e; cases y <;> cases g; exact .var _
  | abs p ih =>
    by_cases s : Sol x.raw
    · have t := (Shape.abs p).sol (e ▸ s)
      rw [← g] at t
      cases x <;> cases e
      cases y <;> cases g
      apply Match.abs
      refine @ih _ _ ?_ rfl rfl
      rintro i j ⟨q,a,b⟩
      exact edges _ _ ⟨_,.under s a,.under t b⟩
    exact .erase s
  | app k w l r =>
    by_cases s : Sol x.raw
    · have t := (Shape.app k w).sol (e ▸ s)
      rw [← g] at t
      cases x <;> cases e <;> cases y <;> cases g
      · apply Match.app
        · refine @l _ _ ?_ rfl rfl
          rintro i j ⟨q,a,b⟩
          exact edges _ _ ⟨_,.left s a,.left t b⟩
        refine @r _ _ ?_ rfl rfl
        rintro i j ⟨q,a,b⟩
        exact edges _ _ ⟨_,.right s a,.right t b⟩
      · have m := @l _ (.abs _) (by
          rintro i j ⟨q,a,b⟩
          exact edges _ _ ⟨_,.left s a,.fn t b⟩) rfl rfl
        cases m with
        | erase d => exact (d s.left).elim
        | abs m =>
          apply Match.right rfl m
          refine @r _ _ ?_ rfl rfl
          rintro i j ⟨q,a,b⟩
          exact edges _ _ ⟨_,.right s a,.arg t b⟩
      · have m := @l (.abs _) _ (by
          rintro i j ⟨q,a,b⟩
          exact edges _ _ ⟨_,.fn s a,.left t b⟩) rfl rfl
        cases m with
        | erase d => exact (d s.left).elim
        | abs m =>
          apply Match.left rfl m
          refine @r _ _ ?_ rfl rfl
          rintro i j ⟨q,a,b⟩
          exact edges _ _ ⟨_,.arg s a,.right t b⟩
      have m := @l (.abs _) (.abs _) (by
        rintro i j ⟨q,a,b⟩
        exact edges _ _ ⟨_,.fn s a,.fn t b⟩) rfl rfl
      cases m with
      | erase d => exact (d s.left).elim
      | abs m =>
        apply Match.old (edges _ _ ⟨_,.root s,.root t⟩) m
        refine @r _ _ ?_ rfl rfl
        rintro i j ⟨q,a,b⟩
        exact edges _ _ ⟨_,.arg s a,.arg t b⟩
    exact .erase s

theorem matchExact (h : Approx v.raw u.raw) : Match false (Edge v u) v u :=
  matchOfEdges h (fun _ _ e => e)

theorem Match.raw {s} (h : Match s E x y) : Approx x.raw y.raw := by
  induction h with
  | erase h => exact .erase h (by simp)
  | var => exact .var _
  | abs _ i => exact .abs i
  | app _ _ i j => exact .app i j
  | old _ _ _ i j | left _ _ _ i j | right _ _ _ i j => exact .app (.abs i) j

theorem Match.self (x : Tree α) : Match true Eq x x := by
  induction x with
  | var => exact .var _
  | abs _ i => exact .abs i
  | app _ _ i j => exact .app i j
  | old _ _ _ i j => exact .old rfl i j

/-- The graph is the least one permitted by the live comparison. -/
theorem edgeCriterion (h : Approx x.raw y.raw) :
    Match false E x y ↔ ∀ i j, Edge x y i j → E i j :=
  ⟨fun k _ _ p => k.edge p, matchOfEdges h⟩

/-- Every named return with distinct starts in ℋ has a path through
    actual surviving occurrences. The two sets may be taken to be
    the names of the old redexes used along the respective reductions. -/
theorem returnPath (a : Initial x) (b : Initial y) (h : Match true Eq x y)
    (l : Steps P x u) (r : Steps Q y v) (w : Approx v.raw u.raw)
    (bad : ¬ H x.raw y.raw) : ∃ i j, P i ∧ Q j ∧ Path (Edge v u) i j :=
  strictClash a b h l r (matchExact w) bad

/-- In an interval between two reducts of a common source, the path
    starts with a name used on the way to the *larger* endpoint.
    Without such a path even the endpoints agree at a common stage. -/
theorem intervalPath (a : Initial x) (l : Steps P x u) (r : Steps Q x v)
    (p : Approx v.raw b) (q : Approx b u.raw) (bad : ¬ Sync v.raw b) :
    ∃ i j, P i ∧ Q j ∧ Path (Edge v u) i j :=
  clash a a (.self _) l r (matchExact (approxTrans p q))
    (fun z => bad (z.2.interval p q))

theorem strictIntervalPath (a : Initial x) (l : Steps P x u) (r : Steps Q x v)
    (p : Approx v.raw b) (q : Approx b u.raw) (bad : ¬ H v.raw b) :
    ∃ i j, P i ∧ Q j ∧ Path (Edge v u) i j :=
  intervalPath a l r p q (fun h => bad h.eqH)

/-- One canonical naming is by the address in reverse order. -/
def name (p : List Bool) : Tm → Tree (List Bool)
  | .v i => var i
  | .lam b => abs (name (false :: p) b)
  | .ap f a =>
    match name (false :: p) f with
    | abs b => old p b (name (true :: p) a)
    | g => app g (name (true :: p) a)

theorem named (t : Tm) (p) : (name p t).raw = t ∧ Initial (name p t) := by
  induction t generalizing p with
  | v => exact ⟨rfl,trivial⟩
  | lam _ ih =>
    obtain ⟨e,h⟩ := ih (false :: p)
    exact ⟨congrArg Tm.lam e,h⟩
  | ap f a i j =>
    obtain ⟨e,h⟩ := i (false :: p)
    obtain ⟨g,k⟩ := j (true :: p)
    generalize ef : name (false :: p) f = v at e h
    rw [name,ef]
    cases v with
    | abs => exact ⟨congr (congrArg Tm.ap e) g,h,k⟩
    | var | app | old => exact ⟨congr (congrArg Tm.ap e) g,trivial,h,k⟩

theorem matchNamed (h : Approx a b) (p) :
    Match true Eq (name p a) (name p b) := by
  induction h generalizing p with
  | erase e => exact .erase (by rw [(named ..).1]; exact e)
  | var => exact .var _
  | abs _ ih => exact .abs (ih _)
  | @app f g a b k w l r =>
    specialize l (false :: p)
    specialize r (true :: p)
    rw [name,name]
    generalize e : name (false :: p) f = x at l
    generalize z : name (false :: p) g = y at l
    cases l with
    | erase d =>
      have ef := (named f (false :: p)).1
      rw [e] at ef
      have raw : (name p (.ap f a)).raw = .ap f a := (named ..).1
      rw [name,e] at raw
      exact .erase (fun s => d (ef.symm ▸ (raw ▸ s : Sol (.ap f a)).left))
    | abs h => exact .old rfl h r
    | var => exact .app (.var _) r
    | app h i => exact .app (.app h i) r
    | old h i j => exact .app (.old h i j) r
    | left h | right h => cases h

end Colour
end RangeH.Marks.Clock
