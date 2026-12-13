import extension.OrderedRanges

/- A variant of Polonsky's classifier with at least one bottom argument
   between consecutive pads. Only the two actions of the controller change.
   The generator, enumeration, search, watchdog and separation proof are reused. -/

namespace RangeH.Spaced
open Tm Guard Code Frontier

/-! ## Spaced actions -/

def half (n : Nat) (x : Tm) := many bot n (ap x (pad n))
def probe (k : Nat) (x : Tm) := half (k+1) (half (k+1) x)

theorem halfCongr {x y} (h : H x y) (n) : H (half n x) (half n y) :=
  manyCongr (.app h (.refl _)) _ _

theorem probeCongr {x y} (h : H x y) (k) : H (probe k x) (probe k y) :=
  halfCongr (halfCongr h _) _

theorem halfI (n) : H (half n ident) ident :=
  (manyCongr (H.beta (v 0) (pad n)) bot n).trans (padMany bot n 0)

theorem halfBot (n) : H (half n bot) bot :=
  (manyCongr (H.botApp _) _ _).trans (manyBot bot n)

theorem probeI (k) : H (probe k ident) ident :=
  (halfCongr (halfI _) _).trans (halfI _)

theorem probeBot (k) : H (probe k bot) bot :=
  (halfCongr (halfBot _) _).trans (halfBot _)

theorem surplus {r d : Nat} (h : r < d) : H (many bot d (pad r)) bot := by
  obtain ⟨m,hm⟩ : ∃ m, d = r + (m+1) := ⟨d-r-1,by omega⟩
  rw [hm,manyAdd,many]
  have a : H (ap (many bot r (pad r)) bot) bot :=
    (H.app (padMany bot r 0) (.refl _)).trans (H.beta (v 0) bot)
  exact (manyCongr a _ _).trans (manyBot bot m)

/-- The second copy kills every nonzero residual pad. -/
theorem finish (r d n : Nat) (hr : r ≤ n) :
    Result (half n (many bot d (pad r))) := by
  by_cases h : r < d
  · exact .inr ((halfCongr (surplus h) n).trans (halfBot _))
  obtain ⟨s,hs⟩ : ∃ s, r = d + s := ⟨r-d,by omega⟩
  rw [hs]
  refine Result.back ?_ (halfCongr (padMany bot d s) n)
  cases s with
  | zero => exact .inl (halfI _)
  | succ s => exact .inr ((manyCongr (padApp s _) bot n).trans (surplus (by omega)))

theorem finishHead {t} (h : Hnf t) (s : Env) (n d : Nat)
    (hs : ∀ i, s i = pad n ∨ s i = bot) (hk : weight t ≤ d) (hd : d ≤ n) :
    Result (half n (many bot d (sub s t))) := by
  induction h generalizing s d with
  | neu g =>
    rcases g.capture s n hs (by omega) with h|⟨r,hr,_,e⟩
    · exact .inr ((halfCongr ((manyCongr h _ _).trans (manyBot bot d)) n).trans (halfBot n))
    · exact (finish r d n hr).back (halfCongr (manyCongr e _ _) n)
  | @abs b _ ih =>
    rw [weight] at hk
    cases d with
    | zero => omega
    | succ d =>
      have e := H.beta (sub (up s) b) bot
      rw [inst_up] at e
      have g : ∀ i, push bot s i = pad n ∨ push bot s i = bot := by
        intro i
        cases i with
        | zero => exact .inr rfl
        | succ i => exact hs i
      exact (ih _ d g (by omega) (by omega)).back (halfCongr (manyCongr e bot d) n)

theorem intercept {t k} (f : Found t k) (ht : Closed t) : Result (probe k t) := by
  obtain ⟨u,r,h,hk⟩ := f.correct
  have hu := r.bdd ht
  refine Result.back ?_ (probeCongr r.eqH k)
  cases h with
  | neu n => exact (n.openOnly hu).elim
  | @abs b h =>
    have q := H.beta (sub (up (fun _ => bot)) b) (pad (k+1))
    rw [inst_up] at q
    have he : sub (up (fun _ => bot)) b = b :=
      Tm.lam.inj (Closed.fixed (t := lam b) hu (fun _ => bot))
    rw [he] at q
    have hs : ∀ i, push (pad (k+1)) (fun _ => bot) i = pad (k+1) ∨
        push (pad (k+1)) (fun _ => bot) i = bot := by intro i; cases i <;> simp [push]
    rw [weight] at hk
    exact (finishHead h _ _ (k+1) hs (by omega) (Nat.le_refl _)).back
      (halfCongr (manyCongr q bot (k+1)) (k+1))

theorem halfSub (s : Env) (n x) : sub s (half n x) = half n (sub s x) := by
  unfold half
  rw [Config.manySub s co,sub,(padClosed _).fixed]

theorem probeSub (s : Env) (k x) : sub s (probe k x) = probe k (sub s x) := by
  unfold probe
  rw [halfSub,halfSub]

theorem halfBound {x} (h : Bdd 1 x) (n) : Bdd 1 (half n x) := by
  have aux {y} (hy : Bdd 1 y) (m) : Bdd 1 (many bot m y) := by
    induction m generalizing y with
    | zero => exact hy
    | succ _ ih => exact ih ⟨hy,embed co 1⟩
  exact aux (y := ap _ _) ⟨h,embed (padClosed _) 1⟩ n

theorem probeBound {x} (h : Bdd 1 x) (k) : Bdd 1 (probe k x) :=
  halfBound (halfBound h _) _

/-! ## State updates

Use the same probe on both branches, with parameter zero on a skip.
The watch list and the challenge are exactly those of the original control. -/

def low (c : Config) (e : Listing) : Config :=
  ⟨c.index+1,probe 0 c.tape,c.challenge e :: c.watch.map pass⟩

def high (c : Config) (k : Nat) : Config :=
  ⟨c.index+1,probe k c.tape,c.watch.map pass⟩

theorem lowInst (c : Config) (e : Listing) (x) :
    inst (low c e).tape x = probe 0 (inst c.tape x) := probeSub _ _ _

theorem highInst (c : Config) (k x) :
    inst (high c k).tape x = probe k (inst c.tape x) := probeSub _ _ _

structure Machine (e : Listing) where
  node : Config → Tm
  start : Closed (node Config.root)
  stop : ∀ c, ¬ c.Ready → ∀ i x, H (ap (act (node c) i) x) bot
  skipNext : ∀ c, c.Ready → H (next (node c) false) (node (low c e))
  skipAct : ∀ c, c.Ready → ∀ x, H (ap (act (node c) false) x) (probe 0 x)
  hitNext : ∀ c, c.Ready → ∀ k, Found (c.challenge e) k →
    H (next (node c) true) (node (high c k))
  hitAct : ∀ c, c.Ready → ∀ k, Found (c.challenge e) k →
    ∀ x, H (ap (act (node c) true) x) (probe k x)
  miss : ∀ c, c.Ready → ¬ Sol (c.challenge e) → ∀ x, H (ap (act (node c) true) x) bot

namespace Machine
variable {e : Listing} (w : Machine e)

/-- A previous challenge with a head form after n passes cuts *both*
children within a uniform finite bound. No infinite tree equality is used. -/
theorem doomed (n) {c : Config} {t} (m : t ∈ c.watch) (u : Hnf (passes n t)) (x y) :
    H (tree (w.node c) x) (tree (w.node c) y) := by
  induction n generalizing c t x y with
  | zero => exact Wiring.cut (w.stop c (fun h => h t m u)) x y
  | succ n ih =>
    by_cases g : c.Ready
    · have mt := List.mem_map_of_mem (f := pass) m
      have l : H (child (w.node c) x false) (child (w.node c) y false) := by
        refine (treeCongr (w.skipNext c g) (.refl _)).trans
          (H.trans ?_ (treeCongr (w.skipNext c g).symm (.refl _)))
        exact ih (c := low c e) (t := pass t) (List.mem_cons_of_mem _ mt) u _ _
      have r : H (child (w.node c) x true) (child (w.node c) y true) := by
        by_cases ok : Sol (c.challenge e)
        · obtain ⟨k,hk⟩ := ok.found
          refine (treeCongr (w.hitNext c g k hk) (.refl _)).trans
            (H.trans ?_ (treeCongr (w.hitNext c g k hk).symm (.refl _)))
          exact ih (c := high c k) (t := pass t) mt u _ _
        · exact treeCongr (.refl _) ((w.miss c g ok x).trans (w.miss c g ok y).symm)
      exact (unfoldTree _ _).eqH.trans ((boxCongr l r).trans (unfoldTree _ _).eqH.symm)
    · exact Wiring.cut (w.stop c g) x y

theorem leftDoomed (c : Config) (h : c.Live) (u : Sol (c.challenge e)) (x y) :
    H (child (w.node c) x false) (child (w.node c) y false) := by
  obtain ⟨n,g⟩ := u.eventually
  refine (treeCongr (w.skipNext c h.ready) (.refl _)).trans
    (H.trans ?_ (treeCongr (w.skipNext c h.ready).symm (.refl _)))
  exact w.doomed n (c := low c e) (t := c.challenge e) (List.mem_cons_self) g _ _

/-- Classical case analysis chooses a branch in the *proof*. The
object-language program unfolds both, without a solvability oracle. -/
def Move (e : Listing) (c : Config) (i : Bool) (d : Config) : Prop :=
  (i = false ∧ ¬ Sol (c.challenge e) ∧ d = low c e) ∨
  (i = true ∧ Sol (c.challenge e) ∧ ∃ k, Found (c.challenge e) k ∧ d = high c k)

theorem canMove (e : Listing) (c : Config) : ∃ z : Bool × Config, Move e c z.1 z.2 := by
  by_cases h : Sol (c.challenge e)
  · obtain ⟨k,r⟩ := h.found
    exact ⟨(true,high c k),.inr ⟨rfl,h,k,r,rfl⟩⟩
  · exact ⟨(false,low c e),.inl ⟨rfl,h,rfl⟩⟩

noncomputable def choice (e : Listing) (c : Config) := Classical.choose (canMove e c)
noncomputable def atDepth (e : Listing) : Nat → Config
  | 0 => Config.root
  | n+1 => (choice e (atDepth e n)).2
noncomputable def dir (e : Listing) (n : Nat) := (choice e (atDepth e n)).1

theorem move (e : Listing) (n : Nat) :
    Move e (atDepth e n) (dir e n) (atDepth e (n+1)) :=
  Classical.choose_spec (canMove e (atDepth e n))

theorem live (e : Listing) (n : Nat) : (atDepth e n).Live := by
  induction n with
  | zero => intro t m; cases m
  | succ n ih =>
    rcases move e n with ⟨_,u,h⟩ | ⟨_,_,k,_,h⟩
    · rw [h]; exact fun t m => ih.leftStep u t m
    · rw [h]; exact ih.mapped

theorem index (e : Listing) (n : Nat) : (atDepth e n).index = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases move e n with ⟨_,_,h⟩ | ⟨_,_,_,_,h⟩ <;> rw [h] <;> exact congrArg Nat.succ ih

noncomputable def trail : Trail where
  state n := w.node (atDepth e n)
  bit := dir e
  closed := w.start
  advance n := by
    have g := (live e n).ready
    rcases move e n with ⟨b,_,h⟩ | ⟨b,_,k,r,h⟩
    · rw [b,h]; exact w.skipNext _ g
    · rw [b,h]; exact w.hitNext _ g k r
  keep n := by
    have g := (live e n).ready
    rcases move e n with ⟨b,_,_⟩ | ⟨b,_,k,r,_⟩
    · rw [b]; exact (w.skipAct _ g _).trans (probeI 0)
    · rw [b]; exact (w.hitAct _ g k r _).trans (probeI k)
  kill n := by
    have g := (live e n).ready
    rcases move e n with ⟨b,_,_⟩ | ⟨b,_,k,r,_⟩
    · rw [b]; exact (w.skipAct _ g _).trans (probeBot 0)
    · rw [b]; exact (w.hitAct _ g k r _).trans (probeBot k)
  off n x y := by
    have g := live e n
    rcases move e n with ⟨b,u,_⟩ | ⟨b,u,_,_,_⟩
    · rw [b]
      exact treeCongr (.refl _) ((w.miss _ g.ready u x).trans (w.miss _ g.ready u y).symm)
    · rw [b]; exact w.leftDoomed _ g u x y

theorem carryEq (x n) : H (w.trail.carry x n) (inst (atDepth e n).tape x) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have g := (live e n).ready
    change H (ap (act (w.node (atDepth e n)) (dir e n)) (w.trail.carry x n)) _
    rcases move e n with ⟨b,_,h⟩ | ⟨b,_,k,r,h⟩
    · rw [b,h,lowInst]
      exact (w.skipAct _ g _).trans (probeCongr ih 0)
    · rw [b,h,highInst]
      exact (w.hitAct _ g k r _).trans (probeCongr ih k)

theorem tapeBound (e : Listing) (n) : Bdd 1 (atDepth e n).tape := by
  induction n with
  | zero => exact Nat.zero_lt_succ 0
  | succ n ih =>
    rcases move e n with ⟨_,_,h⟩ | ⟨_,_,k,_,h⟩
    · rw [h]; exact probeBound ih 0
    · rw [h]; exact probeBound ih k

/-- At the index of the given closed input, divergence yields bottom
already. Otherwise the next test captures the input. -/
theorem complete : w.trail.Complete := by
  intro x hx
  obtain ⟨n,hn⟩ := e.covers x hx
  have eq : (atDepth e n).challenge e = ap (lam (atDepth e n).tape) x := by
    rw [Config.challenge,index,hn]
  have a : H ((atDepth e n).challenge e) (inst (atDepth e n).tape x) := by
    rw [eq]; exact .beta _ _
  rcases move e n with ⟨_,u,_⟩ | ⟨_,_,k,r,h⟩
  · exact ⟨n,.inr ((w.carryEq x n).trans (a.symm.trans (H.toBot u)))⟩
  · have cl : Closed ((atDepth e n).challenge e) := by
      rw [eq]; exact ⟨tapeBound e n,hx⟩
    refine ⟨n+1,(intercept r cl).back ((w.carryEq x (n+1)).trans ?_)⟩
    rw [h,highInst]
    exact probeCongr a.symm k

end Machine

/-! ## Compiling the new transitions -/

variable {J : Type} {u x : J → Tm} {n : J → Nat}

theorem runHalf (h : C u (fun i => num (n i))) (g : C u x) :
    C u (fun i => half (n i) (x i)) :=
  (manyProg co).pull (fun i => (ap (x i) (pad (n i)),n i))
    ((g.app (padProg.pull n h)).duo h)

theorem quoteHalf (h : C u (fun i => num (n i))) (g : C u (fun i => tm (x i))) :
    C u (fun i => tm (half (n i) (x i))) :=
  (manyCode bot).pull (fun i => (ap (x i) (pad (n i)),n i))
    ((g.node (padCode.pull n h)).duo h)

theorem quoteProbe (h : C u (fun i => num (n i))) (g : C u (fun i => tm (x i))) :
    C u (fun i => tm (probe (n i) (x i))) :=
  quoteHalf h.succ (quoteHalf h.succ g)

theorem runProbe : C (fun i : Nat × Tm => box (num i.1) i.2) (fun i => probe i.1 i.2) := by
  have a := C.arg (fun i : Nat × Tm => box (num i.1) i.2)
  exact runHalf a.fst.succ (runHalf a.fst.succ a.snd)

theorem makeAction : ∃ q, Closed q ∧ ∀ k x, Red (ap (ap q (num k)) x) (probe k x) := by
  obtain ⟨p,c,h⟩ := runProbe
  let b := ap p (box (v 1) (v 0))
  refine ⟨lam (lam b),?_,?_⟩
  · exact ⟨embed c 2,boxBdd (a := v 1) (b := v 0) (by simp [Bdd]) (by simp [Bdd])⟩
  intro k x
  refine ((Red.beta (lam b) (num k)).ap (.refl x)).trans ?_
  rw [inst,sub]
  refine (Red.beta _ x).trans ?_
  unfold b inst
  rw [sub,c.fixed,boxSub]
  change Red (sub (push x v) (ap p (box (wk (num k)) (v 0)))) _
  rw [sub,c.fixed,boxSub]
  change Red (ap p (box (inst (wk (num k)) x) x)) _
  rw [inst_wk]
  exact h (k,x)

theorem lowProg {e : Listing} (h : C num (fun n => tm (e.term n))) :
    C config (fun c => config (low c e)) :=
  indexProg.succ.duo ((quoteProbe (n := fun _ => 0) (C.lit (numClosed 0)) tapeProg).duo
    ((challengeProg h).cons tickProg))

theorem highProg : C (fun v : Config × Nat => box (config v.1) (num v.2))
    (fun v => config (high v.1 v.2)) := by
  have a := C.arg (fun v : Config × Nat => box (config v.1) (num v.2))
  let fst := fun v : Config × Nat => v.1
  exact (indexProg.pull fst a.fst).succ.duo
    ((quoteProbe a.snd (tapeProg.pull fst a.fst)).duo (tickProg.pull fst a.fst))

/-- Force the search before allowing the new action to see its input.
    The old action applied to I is I on success and unsolvable on failure. -/
def guarded (a z : Tm) :=
  ap (ap (ap z (pick true)) ident) (ap a (ap z (pick false)))

def quietState (s : Scanner) (e : Listing) (q a r : Tm) (c : Config) :=
  box (box (ap r (config (low c e)))
           (ap r (ap q (box (config c) (ap (startScan s e c) (pick false))))))
      (box (ap a (num 0)) (guarded a (startScan s e c)))

def output (s : Scanner) (e : Listing) (q a r : Tm) (c : Config) :=
  ap (ap (pick (alarm c.watch)) (quietState s e q a r c)) bot

theorem outputProg (s : Scanner) {e : Listing} (h : C num (fun n => tm (e.term n)))
    {q a} (hq : Closed q) (ha : Closed a) :
    C (fun v : Tm × Config => box v.1 (config v.2)) (fun v => output s e q a v.1 v.2) := by
  have v := C.arg (fun v : Tm × Config => box v.1 (config v.2))
  let snd := fun v : Tm × Config => v.2
  have search := (C.lit s.closed).app ((challengeProg h).pull snd v.snd)
  have l := v.fst.app ((lowProg h).pull snd v.snd)
  have k := search.app (C.lit (pickClosed false))
  have r := v.fst.app ((C.lit hq).app (v.snd.duo k))
  have gate := (search.app (C.lit (pickClosed true))).app (C.lit ci)
  have actions := (C.lit (t := ap a (num 0)) ⟨ha,numClosed 0⟩).duo
    (gate.app ((C.lit ha).app k))
  exact ((alertProg.pull snd v.snd).app ((l.duo r).duo actions)).app (C.lit co)

theorem compile {e : Listing} (h : C num (fun n => tm (e.term n))) : Nonempty (Machine e) := by
  obtain ⟨s⟩ := scanner
  obtain ⟨q,hq,rq⟩ := highProg
  obtain ⟨a,ha,ra⟩ := makeAction
  obtain ⟨p,hp,rp⟩ := outputProg s h hq ha
  let st := fun c => ap (loop p) (config c)
  have run (c) : Red (st c) (output s e q a (loop p) c) :=
    (loopRed hp _).trans (rp (loop p,c))
  have go (c : Config) (g : c.Ready) : Red (st c) (quietState s e q a (loop p) c) := by
    refine (run c).trans ?_
    rw [output,quiet.mpr g]
    exact chooseL _ _
  have rt (c : Config) (g : c.Ready) :
      Red (act (st c) true) (guarded a (startScan s e c)) :=
    (actRed (go c g) true).trans (doR _ _ _ _)
  refine ⟨{ node := st, start := ⟨loopClosed hp,configClosed _⟩,
            stop := ?_, skipNext := ?_, skipAct := ?_, hitNext := ?_,
            hitAct := ?_, miss := ?_ }⟩
  · intro c bad i x
    have u : Red (st c) bot := by
      have a : alarm c.watch = true := by
        cases z : alarm c.watch with
        | false => exact (bad (quiet.mp z)).elim
        | true => rfl
      refine (run c).trans ?_
      rw [output,a]; exact chooseR _ _
    exact H.toBot (fun m => not_sol_bot (m.left.left.left.fwd u))
  · intro c g
    exact ((nextRed (go c g) false).trans (goL _ _ _ _)).eqH
  · intro c g x
    exact ((((actRed (go c g) false).trans (doL _ _ _ _)).ap (.refl x)).trans
      (ra 0 x)).eqH
  · intro c g k f
    have numRed := (s.success _ k f).1
    have z : Red (ap q (box (config c) (ap (startScan s e c) (pick false))))
        (config (high c k)) :=
      (Red.ap (.refl _) (boxRed (.refl _) numRed)).trans (rq (c,k))
    exact ((nextRed (go c g) true).trans ((goR _ _ _ _).trans
      (Red.ap (.refl (loop p)) z))).eqH
  · intro c g k f x
    obtain ⟨numRed,old⟩ := s.success _ k f
    have gate := (old ident).eqH.trans (blockI k)
    have ready : H (guarded a (startScan s e c)) (ap a (num k)) :=
      (H.app gate (.app (.refl a) numRed.eqH)).trans (H.beta (v 0) _)
    exact (H.app ((rt c g).eqH.trans ready) (.refl _)).trans (ra k x).eqH
  · intro c g n x
    apply H.toBot
    intro m
    exact s.failure _ n ((m.left.fwd (rt c g)).left.left.left)

end RangeH.Spaced
