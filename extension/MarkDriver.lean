import extension.MarkCode
import extension.MarkCapture

/- Adapt the controller of Spaced.lean to act on marked terms. Both tape
   updates now use the marker probe. The finite watchdog is unchanged.
   The live path fixes every closed token and bottom. -/
namespace RangeH.Marks
open Tm Guard Code Frontier

structure Route where
  state : Nat → Tm
  bit : Nat → Bool
  closed : Closed (state 0)
  advance : ∀ n, H (next (state n) (bit n)) (state (n+1))
  keep : ∀ n t, Closed t → H (ap (act (state n) (bit n)) (token t)) (token t)
  kill : ∀ n, H (ap (act (state n) (bit n)) bot) bot
  off : ∀ n x y, H (child (state n) x (!(bit n))) (child (state n) y (!(bit n)))

namespace Route

variable (p : Route)

def xi := ap (ap drive drive) (p.state 0)

theorem closedXi : Closed p.xi := ⟨⟨driveClosed,driveClosed⟩,p.closed⟩

def carry (x : Tm) : Nat → Tm
  | 0 => x
  | n+1 => ap (act (p.state n) (p.bit n)) (carry x n)

theorem tokenAt {t} (ct : Closed t) (n) : H (p.carry (token t) n) (token t) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (H.app (.refl _) ih).trans (p.keep n t ct)

theorem botAt (n) : H (p.carry bot n) bot := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (H.app (.refl _) ih).trans (p.kill n)

theorem backStep (n x y) (h : H (tree (p.state (n+1)) (p.carry x (n+1)))
    (tree (p.state (n+1)) (p.carry y (n+1)))) :
    H (tree (p.state n) (p.carry x n)) (tree (p.state n) (p.carry y n)) := by
  have z : H (child (p.state n) (p.carry x n) (p.bit n))
      (child (p.state n) (p.carry y n) (p.bit n)) :=
    (treeCongr (p.advance n) (.refl _)).trans
      (h.trans (treeCongr (p.advance n).symm (.refl _)))
  have w := p.off n (p.carry x n) (p.carry y n)
  refine (unfoldTree _ _).eqH.trans (H.trans ?_ (unfoldTree _ _).eqH.symm)
  cases b : p.bit n <;> rw [b] at z w
  · exact boxCongr z w
  · exact boxCongr w z

theorem rewind (n x y) (h : H (tree (p.state n) (p.carry x n))
    (tree (p.state n) (p.carry y n))) : H (ap p.xi x) (ap p.xi y) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (p.backStep n x y h)

theorem merge {x y n} (h : H (p.carry x n) (p.carry y n)) : H (ap p.xi x) (ap p.xi y) :=
  p.rewind n x y (treeCongr (.refl _) h)

theorem readAnswer {T : Env} (ct : ∀ i, Closed (T i)) {x n} (a : Answer T (p.carry x n)) :
    H (ap p.xi x) (ap p.xi bot) ∨ ∃ i, H (ap p.xi x) (ap p.xi (token (T i))) := by
  rcases a with h|⟨i,h⟩
  · exact .inl (p.merge (h.trans (p.botAt n).symm))
  · exact .inr ⟨i,p.merge (h.trans (p.tokenAt (ct i) n).symm)⟩

end Route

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

noncomputable def route : Route where
  state n := w.node (atDepth e n)
  bit := dir e
  closed := w.start
  advance n := by
    have g := (live e n).ready
    rcases move e n with ⟨b,_,h⟩ | ⟨b,_,k,r,h⟩
    · rw [b,h]; exact w.skipNext _ g
    · rw [b,h]; exact w.hitNext _ g k r
  keep n t ct := by
    have g := (live e n).ready
    rcases move e n with ⟨b,_,_⟩ | ⟨b,_,k,r,_⟩
    · rw [b]; exact (w.skipAct _ g _).trans (probeToken ct 0)
    · rw [b]; exact (w.hitAct _ g k r _).trans (probeToken ct k)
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

theorem carryEq (x n) : H (w.route.carry x n) (inst (atDepth e n).tape x) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have g := (live e n).ready
    change H (ap (act (w.node (atDepth e n)) (dir e n)) (w.route.carry x n)) _
    rcases move e n with ⟨b,_,h⟩ | ⟨b,_,k,r,h⟩
    · rw [b,h,lowInst]
      exact (w.skipAct _ g _).trans (probeCongr ih 0)
    · rw [b,h,highInst]
      exact (w.hitAct _ g k r _).trans (probeCongr ih k)


theorem tapeMarked {T : Env} (ct : ∀ i, Closed (T i)) {x} (m : Marked T x)
    (e : Listing) (n) : Marked T (inst (atDepth e n).tape x) := by
  induction n with
  | zero => exact m
  | succ n ih =>
    rcases move e n with ⟨_,_,h⟩ | ⟨_,_,k,_,h⟩
    · rw [h,lowInst]; exact ih.probeNext ct _
    · rw [h,highInst]; exact ih.probeNext ct _

/-- The enumeration runs over the entire marked input, including its
    binder. No decision about the runtime input is made in the program. -/
theorem exhaustive {T : Env} (ct : ∀ i, Closed (T i)) {x} (cx : Closed x) (m : Marked T x) :
    H (ap w.route.xi x) (ap w.route.xi bot) ∨
      ∃ i, H (ap w.route.xi x) (ap w.route.xi (token (T i))) := by
  obtain ⟨n,hn⟩ := e.covers x cx
  have r : Red ((atDepth e n).challenge e) (inst (atDepth e n).tape x) := by
    rw [Config.challenge,index,hn]
    exact .beta _ _
  rcases move e n with ⟨_,u,_⟩ | ⟨_,_,k,f,h⟩
  · exact w.route.readAnswer ct (n := n)
      (.inl ((w.carryEq x n).trans (r.eqH.symm.trans (H.toBot u))))
  · obtain ⟨t,a⟩ := tapeMarked ct m e n
    refine w.route.readAnswer ct (n := n+1) ((intercept ct ⟨t,r.trans a⟩ f).back
      ((w.carryEq x (n+1)).trans ?_))
    rw [h,highInst]
    exact probeCongr r.eqH.symm k

end Machine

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

end RangeH.Marks
