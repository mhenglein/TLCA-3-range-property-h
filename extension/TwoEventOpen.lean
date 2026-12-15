import extension.TwoEventSupply

/- Supplying an unsolvable may introduce many copies of its
   lambda names. No live matching pair can use them. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Index.Origin
open RangeH.Marks.Clock.TwoEvent.History.L

variable {x y t u : L} {P : List Word} {s : MapL}

def Blanks (s : MapL) := ∀ i, (¬ Sol (s i).raw) ∨ ∃ j, s i = fresh j

theorem Blanks.shift (h : Blanks s) : Blanks (shiftL s) := by
  intro i
  cases i with
  | zero => exact .inr ⟨0,rfl⟩
  | succ k =>
    rcases h k with d|⟨j,e⟩
    · left
      change ¬ Sol (liftL Nat.succ (s k)).raw
      rw [rawLift]
      exact fun v => d (Sol.pullRen v)
    exact .inr ⟨j+1,by change liftL Nat.succ (s k) = _; rw [e]; rfl⟩

private theorem below {x y : L} (d : ¬ Sol y.raw) (h : Approx x.raw y.raw) :
    links x y = [] := by
  have e : ¬ Sol x.raw := fun v => d (h.sol v)
  cases x <;> cases y <;> simp [links,e]

theorem unmarked (e : Rich x) (h : Blanks s) (p : Label)
    (r : Approx y.raw (rise p (fill s x)).raw) :
    ((links y (rise p (fill s x))).map Prod.snd).Sublist (slots x) := by
  induction x generalizing s p y with
  | v a i =>
    rw [fill] at r ⊢
    rcases h i with d|⟨j,b⟩
    · rw [below (by rwa [rawRise,rawRise]) r]
      simp
    rw [b]
    cases y <;> simp [rise,links]
  | lam a b i =>
    cases y with
    | v | ap => simp [fill,rise,links]
    | lam q z =>
      rw [fill,rise,links]
      split
      next live =>
        change Approx (Tm.lam z.raw) (Tm.lam (fill (shiftL s) b).raw) at r
        cases r with
        | erase k => exact (k live).elim
        | abs d =>
          have v := i (y := z) e.2 h.shift unit (by rwa [riseZero])
          rw [riseZero] at v
          simp only [List.map_cons,cat,tagAppend _ e.1,slots]
          exact .cons_cons _ v
      simp
  | ap q f a i j =>
    cases y with
    | v | lam => simp [fill,rise,links]
    | ap p' g b =>
      rw [fill,rise,links]
      split
      next live =>
        change Approx (Tm.ap g.raw b.raw) (Tm.ap (fill s f).raw (fill s a).raw) at r
        cases r with
        | erase k => exact (k live).elim
        | app d l =>
          have v := i (y := g) e.2.1 h unit (by rwa [riseZero])
          have w := j (y := b) e.2.2 h unit (by rwa [riseZero])
          rw [riseZero] at v w
          rw [List.map_append]
          exact v.append w
      simp

theorem under (g : Trip P x y) (a p q) : Trip P (fire p q x a) (fire p q y a) := by
  induction g with
  | refl => exact .refl _
  | step h _ i => exact .step (h.fired (.refl ..) _ _) i

private theorem typedFire (e : Typed x) (h : Typed y) :
    Typed (fire (base [4]) (base [5]) x y) := by
  have a : Typed (ap (base [4]) (lam (base [5]) x) y) := ⟨rfl,⟨Nat.le_refl _,e⟩,h⟩
  exact a.red (P := [[5]]) (.step (.beta (List.mem_cons_self ..) (.refl ..) (.refl ..)) (.refl _))

open Tm

variable {d a b l r : Tm}

/-- No restriction on the size or number of lambda copies supplied
    for the free index. The requirement concerns the open path. -/
theorem openArm (lo : ¬ Sol a) (p : Red (inst d b) l) (q : Thin d r)
    (j : Approx l (inst r a)) : H (inst d a) (inst d b) := by
  let o := mark 0 a
  let k := mark 0 b
  let f := mark 0 d
  let plugIn := fire (base [4]) (base [5])
  have low : ¬ Sol o.raw := by simpa [o]
  have t := mark.typed 0 d
  have v : Typed (plugIn f o) := typedFire t (mark.typed ..)
  have w : Typed (plugIn f k) := typedFire t (mark.typed ..)
  have e : Match Eq (plugIn f o) (plugIn f k) :=
    Match.fired closedEq rfl rfl (mark.same ..) (.erase low)
  obtain ⟨P,x,m,g,z⟩ := q.independent
  have h : Trip P (plugIn f o) (plugIn x o) := under m _ _ _
  have read (u c) : (plugIn (mark 0 u) (mark 0 c)).raw = inst u c := by
    unfold plugIn
    rw [rawFire,mark.raw,mark.raw]
  obtain ⟨_,y,u,i⟩ := Trip.label p (plugIn f k) (read ..)
  have e' : Approx y.raw (plugIn x o).raw := by
    unfold plugIn o
    rwa [i,rawFire,mark.raw,g]
  have sub : ((links y (plugIn x o)).map Prod.snd).Sublist (slots x) := by
    apply unmarked (t.red m).rich _ _ e'
    intro n
    cases n with
    | zero => exact .inl (by change ¬ Sol (rise _ o).raw; rwa [rawRise])
    | succ n => exact .inr ⟨n,rfl⟩
  rw [← read d a,← read d b]
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,_,_,u,_,_,s,_⟩ := both (c := .equal) e h u e' v w bad 0
  apply independentRight z _ (List.mem_map.mpr ⟨_,u,rfl⟩) s
  rw [List.map_append]
  exact (List.Sublist.refl _).append sub


/-- A serialization on either arm suffices, including the open one.
    The source of the other path may use any closed input. -/
theorem inputs {f : Tm} (c : Closed f) (w : Closed b) (p : Red (Tm.ap f b) l)
    (q : Red (Tm.ap f (Tm.v 0)) r) (i : Approx l r)
    (h : Thin (Tm.ap f b) l ∨ Thin (Tm.ap f (Tm.v 0)) r) :
    H (Tm.ap f b) (Tm.ap f bot) := by
  have read (u) : inst (Tm.ap f (Tm.v 0)) u = Tm.ap f u := by
    rw [inst,sub,c.fixed]; rfl
  have upper (u) : Red (Tm.ap f u) (inst r u) :=
    (read u) ▸ q.mapSub (s := push u Tm.v) (fun _ => .refl _)
  have cl : Closed l := p.bdd (show Closed (Tm.ap f b) from ⟨c,w⟩)
  have j : Approx l (inst r bot) := by
    have e := i.mapSub (s := push bot Tm.v) (r := push bot Tm.v) (fun _ => .refl _ _)
    rwa [cl.fixed] at e
  rcases h with h|h
  · have k := (Shape.refl false r).plug (blank b)
    exact (interval p (upper b) j k (.inl h)).trans (upper bot).eqH.symm
  have v := openArm (b := b) not_sol_bot (by rwa [read]) h j
  rw [read,read] at v
  exact v.symm

def CopiesLambda (ps : List Contraction) :=
  ∃ d ∈ ps, 2 ≤ uses 0 d.body ∧ 0 < arity d.arg

private theorem alternatives {ps} (e : ¬ CopiesLambda ps) : Cheap ps := by
  intro d m
  have k : ¬ (2 ≤ uses 0 d.body ∧ 0 < arity d.arg) := fun a => e ⟨_,m,a⟩
  unfold Light
  omega

theorem twoLists {f : Tm} {ps qs : List Contraction} (c : Closed f)
    (p : Serial (Tm.ap f ident) ps l) (q : Serial (Tm.ap f (Tm.v 0)) qs r) (i : Approx l r)
    (ne : ¬ H (Tm.ap f ident) (Tm.ap f bot)) : CopiesLambda ps ∧ CopiesLambda qs := by
  constructor
  · apply Classical.byContradiction
    exact fun h => ne (inputs c ci p.red q.red i (.inl ⟨_,p,alternatives h⟩))
  apply Classical.byContradiction
  exact fun h => ne (inputs c ci p.red q.red i (.inr ⟨_,q,alternatives h⟩))

end RangeH.Marks.Clock.TwoEvent.History.Index.Origin
