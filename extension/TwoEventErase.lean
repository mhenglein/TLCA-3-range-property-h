import extension.TwoEventFlag

/- Recover actual erasure from a disappearing price concentrated
   on a single constructor name. -/
namespace RangeH.Marks.Clock.TwoEvent.History.Signed
open Frontier

def strip (k : Nat) : L → Tm
  | .v p i => if k ∈ p.log then bot else .v i
  | .lam p b => if k ∈ p.log then bot else .lam (strip k b)
  | .ap p f x => if k ∈ p.log then bot else .ap (strip k f) (strip k x)

variable {k : Nat} {x y a b : L} {p q : Label} {P : List Word}

theorem strip.below (k) (x : L) : Approx (strip k x) x.raw := by
  induction x with
  | v => rw [strip]; split; exact blank _; exact .var _
  | lam _ _ i => rw [strip]; split; exact blank _; exact .abs i
  | ap _ _ _ i j => rw [strip]; split; exact blank _; exact .app i j

private theorem charged (h : k ∈ p.log) (t) : strip k (rise p t) = bot := by
  cases t <;> simp [strip,rise,cat,h]

private theorem clear (h : k ∉ p.log) (t) : strip k (rise p t) = strip k t := by
  cases t <;> simp [strip,rise,cat,h]

private theorem lift (k r x) : strip k (liftL r x) = ren r (strip k x) := by
  induction x generalizing r with
  | v => rw [strip,liftL,strip]; split; exact (co.weak _).symm; rfl
  | lam _ _ i =>
    rw [strip,liftL,strip]
    split; exact (co.weak _).symm
    rw [ren,i]
  | ap _ _ _ i j =>
    rw [strip,liftL,strip]
    split; exact (co.weak _).symm
    rw [ren,i,j]

private theorem fillStrip (k s x) :
    strip k (fill s x) = sub (fun i => strip k (s i)) (strip k x) := by
  have l (s) : (fun i => strip k (shiftL s i)) = up (fun i => strip k (s i)) := by
    funext i
    cases i with
    | zero => simp [shiftL,consL,fresh,strip,unit,base,up,push]
    | succ => exact lift ..
  induction x generalizing s with
  | v =>
    rw [strip,fill]
    split
    · rw [co.fixed]; exact charged (by assumption) _
    exact clear (by assumption) _
  | lam _ _ i =>
    rw [strip,fill,strip]
    split; exact (co.fixed _).symm
    rw [sub,i,l]
  | ap _ _ _ i j =>
    rw [strip,fill,strip]
    split; exact (co.fixed _).symm
    rw [sub,i,j]

private theorem fired (l : 4 ≤ k) (h : k ∉ p.log) (e : k ∉ q.log) (b x) :
    strip k (fire p q b x) = inst (strip k b) (strip k x) := by
  have c : k ∉ (cat p (tick false q)).log := by simp [cat,tick,h,e]; omega
  have a : k ∉ (tick true q).log := by simp [tick,e]; omega
  rw [fire,clear c,plug,fillStrip,inst]
  congr 1
  funext i
  cases i with
  | zero => exact clear a _
  | succ => simp [consL,fresh,strip,unit,base,push]

private theorem follow (l : 4 ≤ k) (d : Batch P x y) :
    ∃ t, Paired (strip k x) x.raw t y.raw ∧ Twin t (strip k y) := by
  induction d with
  | var p i =>
    rw [strip]
    split
    · exact ⟨_,.erase not_sol_bot (.refl _) (.refl _),.refl _ _⟩
    exact ⟨_,.var _,.var _⟩
  | abs d i =>
    obtain ⟨_,u,t⟩ := i
    rw [strip,strip]
    split
    · exact ⟨_,.erase not_sol_bot (.refl _) (.lam d.raw),.refl _ _⟩
    exact ⟨_,.abs u,.abs t⟩
  | app d e i j =>
    obtain ⟨_,u,t⟩ := i
    obtain ⟨_,v,w⟩ := j
    rw [strip,strip]
    split
    · exact ⟨_,.erase not_sol_bot (.refl _) (.ap d.raw e.raw),.refl _ _⟩
    exact ⟨_,.app u v,.app t w⟩
  | @beta p r b a x y h d e i j =>
    obtain ⟨_,u,t⟩ := i
    obtain ⟨_,v,w⟩ := j
    rw [strip,rawFire]
    by_cases s : k ∈ p.log
    · rw [if_pos s,fire,charged (by simp [cat,s])]
      exact ⟨_,.erase not_sol_bot (.refl _) (.beta d.raw e.raw),.refl _ _⟩
    rw [if_neg s,strip]
    by_cases z : k ∈ r.log
    · rw [if_pos z,fire,charged (by simp [cat,tick,z])]
      exact ⟨_,.erase (fun h => not_sol_bot h.left) (.refl _) (.beta d.raw e.raw),
        .erase (fun h => not_sol_bot h.left) (fun _ => not_sol_bot)⟩
    rw [if_neg z,fired l s z]
    exact ⟨_,.beta u v,t.plug w⟩

theorem strip.sync (l : 4 ≤ k) (d : Trip P x y) (v : Sync (strip k y) y.raw) :
    Sync (strip k x) x.raw := by
  induction d with
  | refl => exact v
  | step p _ i =>
    obtain ⟨_,a,b⟩ := follow l p
    exact a.sync.mpr (Sync.trans ⟨0,b⟩ (i v))

def unitRate (k : Nat) : Rate := fun i => if i = k then 1 else 0

private theorem miss (l : 4 ≤ k) {p q} (h : AtRate (unitRate k) nil p q) : k ∉ p := by
  have z : amount (unitRate k) p = 0 := by rwa [AtRate,zero] at h
  have aux (w) : 0 ≤ amount (unitRate k) w ∧ (amount (unitRate k) w = 0 → k ∉ w) := by
    induction w with
    | nil => simp [amount]
    | cons i w u =>
      by_cases g : i = k
      · subst i; simp [amount,unitRate,show ¬ k < 4 by omega] at *; omega
      simp [amount,unitRate,g,Ne.symm g] at *
      exact u
  exact (aux p).2 z

private theorem cold (l : 4 ≤ k) (d : Match (AtRate (unitRate k) nil) x y) :
    Twin (strip k x) x.raw := by
  induction d with
  | erase h => exact .erase (fun s => h ((strip.below ..).sol s)) (fun _ => h)
  | var _ h => rw [strip,if_neg (miss l h)]; exact .var _
  | abs h _ i => rw [strip,if_neg (miss l h)]; exact .abs i
  | app h _ _ i j => rw [strip,if_neg (miss l h)]; exact .app i j

theorem Dies.erase (d : Dies (unitRate k) x) (l : 4 ≤ k) :
    Sync (strip k x) x.raw := by
  obtain ⟨_,_,p,h⟩ := d
  exact strip.sync l p ⟨0,cold l h⟩

end RangeH.Marks.Clock.TwoEvent.History.Signed
