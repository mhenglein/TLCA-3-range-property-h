import RangeH.Watch

namespace RangeH.Code
open Tm Guard

def skip := lam (ap (v 0) ident)
theorem skipClosed : Closed skip := ⟨Nat.zero_lt_succ _,embed ci 1⟩
theorem skipRed (x) : Red (ap skip x) (ap x ident) := by
  refine (Red.beta _ _).trans ?_
  rw [inst,sub,ci.fixed]
  exact .refl _

/-- At a quiet node the state has two fields, each a pair. The first
holds the successor states and the second the payload actions. Demand
for the right action forces the unbounded search even on junk payloads. -/
def startScan (s : Scanner) (e : Listing) (c : Config) := ap s.run (tm (c.challenge e))

def quietNode (s : Scanner) (e : Listing) (q r : Tm) (c : Config) :=
  box (box (ap r (config (c.left e)))
           (ap r (ap q (box (config c) (ap (startScan s e c) (pick false))))))
      (box skip (ap (startScan s e c) (pick true)))

def emit (s : Scanner) (e : Listing) (q r : Tm) (c : Config) :=
  ap (ap (pick (alarm c.watch)) (quietNode s e q r c)) bot

theorem emitProg (s : Scanner) {e : Listing} (h : C num (fun n => tm (e.term n)))
    {q} (hq : Closed q) :
    C (fun a : Tm × Config => box a.1 (config a.2)) (fun a => emit s e q a.1 a.2) := by
  have a := C.arg (fun a : Tm × Config => box a.1 (config a.2))
  let snd := fun a : Tm × Config => a.2
  have search := (C.lit s.closed).app ((challengeProg h).pull snd a.snd)
  have low := a.fst.app ((leftProg h).pull snd a.snd)
  have arg := a.snd.duo (search.app (C.lit (pickClosed false)))
  have high := a.fst.app ((C.lit hq).app arg)
  have actions := (C.lit skipClosed).duo (search.app (C.lit (pickClosed true)))
  exact ((alertProg.pull snd a.snd).app ((low.duo high).duo actions)).app (C.lit co)

theorem goL (a b c d) : Red (next (box (box a b) (box c d)) false) a :=
  ((projL _ _).ap (.refl _)).trans (projL _ _)
theorem goR (a b c d) : Red (next (box (box a b) (box c d)) true) b :=
  ((projL _ _).ap (.refl _)).trans (projR _ _)
theorem doL (a b c d) : Red (act (box (box a b) (box c d)) false) c :=
  ((projR _ _).ap (.refl _)).trans (projL _ _)
theorem doR (a b c d) : Red (act (box (box a b) (box c d)) true) d :=
  ((projR _ _).ap (.refl _)).trans (projR _ _)

theorem nextRed {s t} (p : Red s t) (i) : Red (next s i) (next t i) :=
  .ap (.ap p (.refl _)) (.refl _)
theorem actRed {s t} (p : Red s t) (i) : Red (act s i) (act t i) :=
  .ap (.ap p (.refl _)) (.refl _)

/-- All transitions, including both ways a branch can fail, are realized
by the same closed state generator. -/
theorem wire {e : Listing} (h : C num (fun n => tm (e.term n))) : Nonempty (Wiring e) := by
  obtain ⟨s⟩ := scanner
  obtain ⟨q,hq,rq⟩ := rightProg
  obtain ⟨p,hp,rp⟩ := emitProg s h hq
  let st := fun c => ap (loop p) (config c)
  have run (c) : Red (st c) (emit s e q (loop p) c) :=
    (loopRed hp _).trans (rp (loop p,c))
  have go (c : Config) (g : c.Ready) : Red (st c) (quietNode s e q (loop p) c) := by
    refine (run c).trans ?_
    rw [emit,quiet.mpr g]
    exact chooseL _ _
  have rt (c : Config) (g : c.Ready) :
      Red (act (st c) true) (ap (startScan s e c) (pick true)) :=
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
      rw [emit,a]; exact chooseR _ _
    exact H.toBot (fun m => not_sol_bot (m.left.left.left.fwd u))
  · intro c g
    exact ((nextRed (go c g) false).trans (goL _ _ _ _)).eqH
  · intro c g x
    exact ((((actRed (go c g) false).trans (doL _ _ _ _)).ap (.refl x)).trans
      (skipRed x)).eqH
  · intro c g k f
    have a := (s.success _ k f).1
    have z : Red (ap q (box (config c) (ap (startScan s e c) (pick false))))
        (config (c.right k)) :=
      (Red.ap (.refl _) (boxRed (.refl _) a)).trans (rq (c,k))
    exact ((nextRed (go c g) true).trans ((goR _ _ _ _).trans
      (Red.ap (.refl (loop p)) z))).eqH
  · intro c g k f x
    exact (((rt c g).ap (.refl x)).trans ((s.success _ k f).2 x)).eqH
  · intro c g n x
    apply H.toBot
    intro m
    exact s.failure _ n ((m.left.fwd (rt c g)).left)

theorem trail_exists {e : Listing} (h : C num (fun n => tm (e.term n))) :
    ∃ p : Trail, p.Complete := by
  obtain ⟨w⟩ := wire h
  exact ⟨w.trail,w.complete⟩

end RangeH.Code
