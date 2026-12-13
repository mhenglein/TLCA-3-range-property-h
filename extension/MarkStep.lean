import extension.NoMeets

/- Actions on terms of the form λz. X (z T₁) ... (z Tₘ).
   The bound variable z protects the supplied tags from X. -/
namespace RangeH.Marks
open Tm Guard Code Frontier

/-- Delay a call to the last argument by n unused binders. -/
def waitFor : Nat → Tm → Tm
  | 0, a => lam (ap (v 0) (wk a))
  | n+1, a => lam (wk (waitFor n a))

def gate (n : Nat) := lam (waitFor n (ap (v 1) (v 0)))

def feed (n : Nat) (x : Tm) := ap (many bot n x) ident

def stageOne (n : Nat) (f : Tm) :=
  lam (feed n (ap (wk f) (gate n)))

def probe (k : Nat) (f : Tm) := stageOne (k+1) (stageOne (k+1) f)

def label (t : Tm) := ap (v 0) t
def token (t : Tm) := lam (label t)
def tagged (T : Env) (u : Tm) := lam (sub (fun i => label (T i)) u)

/-- The unmarked syntax just before the next stage. -/
def advance (n : Nat) (u : Tm) :=
  feed n (sub (fun i => waitFor n (v i)) u)

theorem waitSub (s : Env) (n : Nat) (a) :
    sub s (waitFor n a) = waitFor n (sub s a) := by
  induction n with
  | zero => simp only [waitFor,sub,sub_wk]; rfl
  | succ n ih => rw [waitFor,sub,sub_wk,ih,waitFor]

theorem feedSub (s : Env) (n : Nat) (a) :
    sub s (feed n a) = feed n (sub s a) := by
  rw [feed,sub,Config.manySub s co,ci.fixed,feed]

theorem gateSub (s : Env) (n) : sub (up s) (gate n) = gate n := by
  rw [gate,sub,waitSub,sub,sub,sub]
  rfl

theorem stageSub (s : Env) (n) (x) : sub s (stageOne n x) = stageOne n (sub s x) := by
  rw [stageOne,sub,feedSub,sub,sub_wk,gateSub,stageOne]

theorem probeSub (s : Env) (k x) : sub s (probe k x) = probe k (sub s x) := by
  rw [probe,stageSub,stageSub,probe]

theorem feedCongr {x y} (h : H x y) (n) : H (feed n x) (feed n y) :=
  .app (manyCongr h _ _) (.refl _)

theorem stageCongr {x y} (h : H x y) (n) : H (stageOne n x) (stageOne n y) :=
  .abs (feedCongr (.app (h.mapRen _) (.refl _)) _)

theorem probeCongr {x y} (h : H x y) (n) : H (probe n x) (probe n y) :=
  stageCongr (stageCongr h _) _

theorem manyRed {a b} (r : Red a b) (n) : Red (many bot n a) (many bot n b) := by
  induction n generalizing a b with
  | zero => exact r
  | succ _ ih => exact ih (r.ap (.refl _))

theorem feedRed {a b} (r : Red a b) (n) : Red (feed n a) (feed n b) :=
  (manyRed r n).ap (.refl _)

theorem stageRed {a b} (r : Red a b) (n) : Red (stageOne n a) (stageOne n b) :=
  .lam (feedRed ((r.mapRen _).ap (.refl _)) _)

theorem probeRed {a b} (r : Red a b) (k) : Red (probe k a) (probe k b) :=
  stageRed (stageRed r _) _

theorem gateRed (n) (t) : Red (ap (gate n) t) (waitFor n (label t)) := by
  have h := Red.beta (waitFor n (ap (v 1) (v 0))) t
  rw [inst,waitSub] at h
  exact h

theorem openRed (n b) :
    Red (ap (wk (lam b)) (gate n)) (sub (push (gate n) (fun i => v (i+1))) b) := by
  have p := Red.beta (ren (inc Nat.succ) b) (gate n)
  rw [inst,sub_ren] at p
  have e : (fun i => push (gate n) v (inc Nat.succ i)) =
      push (gate n) (fun i => v (i+1)) := funext fun i => by cases i <;> rfl
  rw [e] at p
  exact p

/-- The gate cannot introduce a new tag. At each occurrence it delays
    the same marked variable, even when the input has duplicated it. -/
theorem advanceRed (T : Env) (ct : ∀ i, Closed (T i)) (u n) :
    Red (stageOne n (tagged T u)) (tagged T (advance n u)) := by
  apply Red.lam
  rw [advance,feedSub]
  apply feedRed
  refine (openRed n _).trans ?_
  rw [sub_sub,sub_sub]
  apply (Red.refl u).mapSub
  intro i
  rw [label,sub,(ct i).fixed,waitSub]
  exact gateRed n _

theorem advanceTwice (T : Env) (ct : ∀ i, Closed (T i)) (u k) :
    Red (probe k (tagged T u)) (tagged T (advance (k+1) (advance (k+1) u))) :=
  (stageRed (advanceRed T ct u _) _).trans (advanceRed T ct _ _)

theorem waitApp (n) (a b) : H (ap (waitFor (n+1) a) b) (waitFor n a) :=
  (H.beta _ _).trans (by rw [inst_wk]; exact .refl _)

theorem waitEnd (a b) : H (ap (waitFor 0 a) b) (ap b a) := by
  have r := H.beta (ap (v 0) (wk a)) b
  change H _ (ap b (inst (wk a) b)) at r
  rw [inst_wk] at r
  exact r

theorem manyWait (n r) (a) : H (many bot n (waitFor (n+r) a)) (waitFor r a) := by
  induction n with
  | zero => simp only [Nat.zero_add,many]; exact .refl _
  | succ n ih =>
    rw [Nat.succ_add,many]
    exact (manyCongr (waitApp _ _ _) bot n).trans ih

theorem feedWait (n a) : H (feed n (waitFor n a)) a :=
  (H.app (manyWait n 0 a) (.refl ident)).trans ((waitEnd _ _).trans (H.beta (v 0) _))

theorem feedBot (n) : H (feed n bot) bot :=
  (H.app (manyBot bot n) (.refl _)).trans (H.botApp _)

theorem absBot : H (lam bot) bot :=
  H.toBot (by intro h; cases h with | under s => exact not_sol_bot s)

theorem stageBot (n) : H (stageOne n bot) bot := by
  unfold stageOne wk
  rw [co.weak]
  exact (H.abs ((feedCongr (H.botApp _) n).trans (feedBot n))).trans absBot

theorem probeBot (k) : H (probe k bot) bot :=
  (stageCongr (stageBot _) _).trans (stageBot _)

theorem stageToken {t} (ct : Closed t) (n) : H (stageOne n (token t)) (token t) := by
  have r := advanceRed (fun _ => t) (fun _ => ct) (v 0) n
  unfold advance tagged at r
  simp only [feedSub,sub,waitSub] at r
  exact r.eqH.trans (.abs (feedWait _ _))

theorem probeToken {t} (ct : Closed t) (k) : H (probe k (token t)) (token t) :=
  (stageCongr (stageToken ct _) _).trans (stageToken ct _)

end RangeH.Marks
