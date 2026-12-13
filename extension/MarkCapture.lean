import extension.MarkStep
import extension.MarkArity

/- A normal head reached by the search selects a tag or is erased. -/
namespace RangeH.Marks
open Tm Guard Code Frontier

def Answer (T : Env) (x : Tm) : Prop :=
  H x bot ∨ ∃ i, H x (token (T i))

theorem Answer.back {T x y} (a : Answer T y) (e : H x y) : Answer T x := by
  rcases a with h|⟨i,h⟩
  · exact .inl (e.trans h)
  · exact .inr ⟨i,e.trans h⟩

theorem feedLate (a : Tm) {r d} (lt : r < d) : H (feed d (waitFor r a)) bot := by
  obtain ⟨m,hm⟩ : ∃ m, d = r + (m+1) := ⟨d-r-1,by omega⟩
  rw [hm,feed,manyAdd,many]
  have dead := (H.app (manyWait r 0 a) (.refl bot)).trans
    ((waitEnd a bot).trans (H.botApp _))
  exact (H.app ((manyCongr dead bot m).trans (manyBot bot m)) (.refl ident)).trans (H.botApp _)

/-- Too few old arguments leave a delayed call. The second block
    supplies bottom where its last argument is expected. -/
theorem rejectShort (a : Tm) {r n} (lt : r < n) :
    H (stageOne n (lam (waitFor r a))) bot := by
  have p := (openRed n (waitFor r a)).eqH
  rw [waitSub] at p
  exact (H.abs ((feedCongr p n).trans (feedLate _ lt))).trans absBot

theorem finish {T : Env} (ct : ∀ i, Closed (T i)) (i d r n) (hr : r ≤ n) :
    Answer T (stageOne n (lam (feed d (waitFor r (label (T i)))))) := by
  by_cases lt : r < d
  · exact .inl ((stageCongr ((H.abs (feedLate _ lt)).trans absBot) n).trans (stageBot _))
  by_cases eq : r = d
  · subst d
    exact .inr ⟨i,(stageCongr (.abs (feedWait _ _)) n).trans (stageToken (ct i) n)⟩
  obtain ⟨m,hm⟩ : ∃ m, r = d + (m+1) := ⟨r-d-1,by omega⟩
  rw [hm]
  have a := (H.app (manyWait d (m+1) (label (T i))) (.refl ident)).trans (waitApp _ _ _)
  exact .inl ((stageCongr (.abs a) n).trans (rejectShort _ (by omega)))

def Slots (T : Env) (s : Env) (n : Nat) :=
  ∀ j, s j = bot ∨ ∃ i, s j = waitFor n (label (T i))

theorem neutral {T t} (h : Neutral t) {s n} (slots : Slots T s n) (k : span t ≤ n) :
    H (sub s t) bot ∨
      ∃ i r, r ≤ n ∧ n < r + span t ∧ H (sub s t) (waitFor r (label (T i))) := by
  induction h with
  | var j =>
    rcases slots j with e|⟨i,e⟩
    · left; rw [sub,e]; exact .refl _
    · right; exact ⟨i,n,Nat.le_refl _,by simp [span],by rw [sub,e]; exact .refl _⟩
  | @app t a _ ih =>
    rw [span] at k ⊢
    rcases ih (by omega) with e|⟨i,r,l,g,e⟩
    · exact .inl ((H.app e (.refl _)).trans (H.botApp _))
    cases r with
    | zero => omega
    | succ r => exact .inr ⟨i,r,by omega,by omega,(H.app e (.refl _)).trans (waitApp _ _ _)⟩

theorem atHead {T : Env} (ct : ∀ i, Closed (T i)) {t} (h : Hnf t) (s : Env) (d n)
    (slots : Slots T s n) (lo : span t ≤ d) (hi : d ≤ n) :
    Answer T (stageOne n (lam (feed d (sub s t)))) := by
  induction h generalizing s d with
  | neu g =>
    rcases neutral g slots (by omega) with e|⟨i,r,l,_,e⟩
    · have a := (H.abs ((feedCongr e d).trans (feedBot _))).trans absBot
      exact .inl ((stageCongr a n).trans (stageBot n))
    · exact (finish ct i d r n l).back (stageCongr (.abs (feedCongr e d)) n)
  | @abs b _ ih =>
    rw [span] at lo
    cases d with
    | zero => omega
    | succ d =>
      have e := H.beta (sub (up s) b) bot
      rw [inst_up] at e
      have sl : Slots T (push bot s) n := by
        intro j
        cases j with
        | zero => exact .inl rfl
        | succ j => exact slots j
      exact (ih _ d sl (by omega) (by omega)).back (stageCongr (.abs (feedCongr e d)) n)

def Marked (T : Env) (x : Tm) : Prop := ∃ u, Red x (tagged T u)

theorem Marked.probeNext {T : Env} (ct : ∀ i, Closed (T i)) {x} (m : Marked T x) (k) :
    Marked T (probe k x) := by
  obtain ⟨u,h⟩ := m
  exact ⟨_,(probeRed h k).trans (advanceTwice T ct u k)⟩

theorem intercept {T : Env} (ct : ∀ i, Closed (T i)) {x k}
    (m : Marked T x) (f : Found x k) : Answer T (probe k x) := by
  obtain ⟨u,r⟩ := m
  obtain ⟨b,d,hb,_⟩ := f.correct
  have sol : Sol (tagged T u) := (hb.sol.back d).fwd r
  have hu : Sol u := by cases sol with | under s => exact Sol.pull s
  obtain ⟨h,red,q⟩ := sol_iff_hnf.mp hu
  have bound := markedSpan (fun i => label (T i)) (fun _ => .app (.var 0)) r f red q
  have a : Red x (tagged T h) :=
    r.trans (.lam (red.mapSub (fun _ => .refl _)))
  refine Answer.back ?_ ((probeRed a k).eqH.trans (stageCongr (advanceRed T ct h _).eqH _))
  unfold tagged advance
  rw [feedSub,sub_sub]
  simp only [waitSub,sub]
  exact atHead ct q _ _ _ (fun j => .inr ⟨j,rfl⟩) (by omega) (Nat.le_refl _)

end RangeH.Marks
