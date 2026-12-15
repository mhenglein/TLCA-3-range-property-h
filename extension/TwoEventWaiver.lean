import extension.TwoEventScreen

/- A condition on a single arm, evaluated in the original context
   of each contraction. No stability hypothesis on a class of rules. -/
namespace RangeH.Marks.Clock.TwoEvent.History
open RangeH.Marks.Clock.TwoEvent.History.L
open Frontier

variable {p q r : Label} {x y a b : L} {d e z u w t : Tm}

theorem Light.raise (h : Light u x) (k : cost toll p.log = 0) : Light u (rise p x) := by
  have h' (q : Label) (e : cost toll q.log = 0) : cost toll (cat p q).log = 0 := by
    simp [cost,cat] at k e ⊢
    omega
  cases h with
  | erase d => exact .erase d
  | var _ h => exact .var _ (h' _ h)
  | abs e h => exact .abs (h' _ e) h
  | app e h g => exact .app (h' _ e) h g

theorem Light.lift (h : Light u x) (s) : Light (ren s u) (liftL s x) := by
  induction h generalizing s with
  | erase d => exact .erase (fun e => d (Sol.pullRen e))
  | var _ h => exact .var _ h
  | abs e _ i => exact .abs e (i _)
  | app e _ _ i j => exact .app e (i _) (j _)

theorem Light.subst (h : Light u x) {s : Env} {f : MapL}
    (m : ∀ i, Light (s i) (f i)) : Light (sub s u) (fill f x) := by
  induction h generalizing s f with
  | erase d => exact .erase (fun e => d (Sol.pull e))
  | var i h => exact (m i).raise h
  | app e _ _ i j => exact .app e (i m) (j m)
  | abs e _ i =>
    apply Light.abs e
    apply i
    intro n
    cases n with
    | zero => exact .var _ rfl
    | succ n => exact (m n).lift _

theorem Light.fired (h : Light u b) (k : ¬ Sol w)
    (c : cost toll p.log = 0) (l : cost toll r.log = 0) :
    Light (inst u w) (fire p r b x) := by
  have z : cost toll (cat p (tick false r)).log = 0 := by
    simp [cost,cat,tick,toll] at c l ⊢
    omega
  apply Light.raise _ z
  apply h.subst
  intro n
  cases n with
  | zero => exact .erase k
  | succ => exact .var _ rfl

/-- One β step together with the alternative that replaces its
    operand by Ω without contracting the redex. -/
inductive Clip : Tm → Tm → Tm → Prop where
  | beta (d a : Tm) : Clip (.ap (.lam d) a) (.ap (.lam d) bot) (inst d a)
  | abs {x y z : Tm} : Clip x y z → Clip (.lam x) (.lam y) (.lam z)
  | left {x y z : Tm} (a : Tm) : Clip x y z → Clip (.ap x a) (.ap y a) (.ap z a)
  | right {x y z : Tm} (f : Tm) : Clip x y z → Clip (.ap f x) (.ap f y) (.ap f z)

theorem Clip.slot {C} (h : Slot C) (d a : Tm) :
    Clip (C (.ap (.lam d) a)) (C (.ap (.lam d) bot)) (C (inst d a)) := by
  induction h with
  | hole => exact .beta _ _
  | abs _ i => exact .abs i
  | left _ _ i => exact .left _ i
  | right _ _ i => exact .right _ i

theorem Clip.raw (h : Clip d e t) : Approx e d ∧ Par d t := by
  induction h with
  | beta => exact ⟨.app (.refl _ _) (blank _),.beta (.refl _) (.refl _)⟩
  | abs _ i => exact ⟨.abs i.1,.lam i.2⟩
  | left _ _ i => exact ⟨.app i.1 (.refl _ _),.ap i.2 (.refl _)⟩
  | right _ _ i => exact ⟨.app (.refl _ _) i.1,.ap (.refl _) i.2⟩

private theorem absent (d : ¬ Sol z) (p : Par u t) (y : L) :
    ∃ w, Light w y ∧ Paired z u w t :=
  ⟨_,.erase d,.erase d (.refl _) p⟩

/-- Follow the same redex in any pruning which has not paid for
    an operand and no longer needs the argument in question. -/
theorem Clip.follow (h : Clip d e t) (g : x.raw = d) :
    ∃ P y, Batch P x y ∧ y.raw = t ∧ ∀ z, Light z x → Approx z e →
      ∃ w, Light w y ∧ Paired z d w t := by
  induction h generalizing x with
  | beta d a =>
    cases x with
    | v | lam => cases g
    | ap p f x =>
      cases f with
      | v | ap => cases g
      | lam r b =>
        cases g
        have k : Batch [r.log] (ap p (lam r b) x) (fire p r b x) :=
          .beta (List.mem_cons_self ..) (.refl _ _) (.refl _ _)
        have j : Par (Tm.ap (.lam b.raw) x.raw) (inst b.raw x.raw) :=
          .beta (.refl _) (.refl _)
        refine ⟨_,_,k,rawFire ..,?_⟩
        intro z c l
        cases c with
        | erase d => exact absent d j _
        | @app _ g a _ _ h m u =>
          cases m with
          | erase d => exact absent (fun k => d k.left) j _
          | abs e f =>
            cases l with
            | erase n => exact absent n j _
            | app _ o =>
              exact ⟨_,f.fired (fun k => not_sol_bot (o.sol k)) h e,
                .beta (pairRefl f.raw) (pairRefl u.raw)⟩
  | abs h i =>
    cases x with
    | v | ap => cases g
    | lam p b =>
      cases g
      obtain ⟨P,y,k,rfl,j⟩ := i (x := b) rfl
      refine ⟨_,_,.abs k,rfl,?_⟩
      intro z c l
      cases c with
      | erase d => exact absent d (.lam h.raw.2) _
      | abs e v =>
        cases l with
        | erase d => exact absent d (.lam h.raw.2) _
        | abs m =>
          obtain ⟨_,s,r⟩ := j _ v m
          exact ⟨_,.abs e s,.abs r⟩
  | left a h i =>
    cases x with
    | v | lam => cases g
    | ap p f b =>
      cases g
      obtain ⟨P,y,k,rfl,j⟩ := i (x := f) rfl
      refine ⟨_,_,.app k (.refl ..),rfl,?_⟩
      intro z c l
      cases c with
      | erase d => exact absent d (.ap h.raw.2 (.refl _)) _
      | app e v u =>
        cases l with
        | erase d => exact absent d (.ap h.raw.2 (.refl _)) _
        | app m _ =>
          obtain ⟨_,s,r⟩ := j _ v m
          exact ⟨_,.app e s u,.app r (pairRefl u.raw)⟩
  | right f h i =>
    cases x with
    | v | lam => cases g
    | ap p f b =>
      cases g
      obtain ⟨P,y,k,rfl,j⟩ := i (x := b) rfl
      refine ⟨_,_,.app (.refl ..) k,rfl,?_⟩
      intro z c l
      cases c with
      | erase d => exact absent d (.ap (.refl _) h.raw.2) _
      | app e u v =>
        cases l with
        | erase d => exact absent d (.ap (.refl _) h.raw.2) _
        | app _ m =>
          obtain ⟨_,s,r⟩ := j _ v m
          exact ⟨_,.app e u s,.app (pairRefl u.raw) r⟩

theorem Clip.spares (h : Clip d e t) (k : Sync e d) (g : x.raw = d) (s : Spare x) :
    ∃ P y, Batch P x y ∧ y.raw = t ∧ Spare y := by
  obtain ⟨P,y,b,rfl,f⟩ := h.follow g
  subst d
  obtain ⟨u,c,i⟩ := s
  obtain ⟨z,m⟩ := commonExists c.raw h.raw.1
  obtain ⟨w,l,p⟩ := f z (c.down m.1) m.2.1
  exact ⟨_,_,b,rfl,_,l,p.sync.mp ((m.sync h.raw.1 i).trans k)⟩

/-- At each chosen contraction, replacing its argument by Ω in
    the current term gives agreement at some common stage. -/
inductive Dispensable : Tm → Tm → Prop where
  | nil (x : Tm) : Dispensable x x
  | next {x y z w : Tm} : Clip x z y → Sync z x → Dispensable y w → Dispensable x w

theorem Dispensable.red (h : Dispensable d e) : Red d e := by
  induction h with
  | nil => exact .refl _
  | next f _ _ i => exact .step f.raw.2 i

theorem Dispensable.atSlot {C} (s : Slot C) (d a : Tm)
    (e : Sync (C (.ap (.lam d) bot)) (C (.ap (.lam d) a))) :
    Dispensable (C (.ap (.lam d) a)) (C (inst d a)) :=
  .next (Clip.slot s d a) e (.nil _)

theorem Dispensable.track (h : Dispensable d e) (g : x.raw = d) (s : Spare x) :
    ∃ P y, Trip P x y ∧ y.raw = e ∧ Spare y := by
  induction h generalizing x with
  | nil => exact ⟨[],_,.refl _,g,s⟩
  | next h k _ i =>
    obtain ⟨P,b,u,e,j⟩ := h.spares k g s
    obtain ⟨Q,_,l,rfl,m⟩ := i e j
    exact ⟨P++Q,_,.step (u.mono (List.subset_append_left ..))
      (l.mono (List.subset_append_right ..)),rfl,m⟩

theorem name.spare (d) : Spare (name 0 d) := by
  have aux (x n) : Light x (name n x) := by
    induction x generalizing n with
    | v => exact .var _ (by simp [cost,toll,base])
    | ap _ _ i j => exact .app (by simp [cost,toll,base]) (i _) (j _)
    | lam _ i => exact .abs (by simp [cost,toll,base]) (i _)
  exact ⟨_,aux _ _,by rw [name.raw]; exact .refl _⟩

/-- Either arm may be arbitrary. The qualifying arm is tested
    at its actual steps, before each contraction. -/
theorem oneArm (l : Approx d e) (p : Red d u) (q : Red e w) (r : Approx w u)
    (c : Dispensable d u ∨ Dispensable e w) : Sync d e ∧ Sync w u := by
  have h : ∃ P Q a b, Trip P (name 0 d) a ∧ Trip Q (name 0 e) b ∧
      a.raw = u ∧ b.raw = w ∧ (Spare a ∨ Spare b) := by
    rcases c with i|j
    · obtain ⟨_,_,f,k,g⟩ := i.track (name.raw ..) (name.spare _)
      obtain ⟨_,_,s,t⟩ := Trip.label q (name 0 e) (name.raw ..)
      exact ⟨_,_,_,_,f,s,k,t,.inl g⟩
    obtain ⟨_,_,f,k⟩ := Trip.label p (name 0 d) (name.raw ..)
    obtain ⟨_,_,s,t,g⟩ := j.track (name.raw ..) (name.spare _)
    exact ⟨_,_,_,_,f,s,k,t,.inr g⟩
  obtain ⟨_,_,_,_,f,s,rfl,rfl,v⟩ := h
  simpa only [name.raw] using spared (name.matching l 0) f s r v

theorem oneArmInterval (p : Red d u) (q : Red d w) (i : Approx w z) (j : Approx z u)
    (c : Dispensable d u ∨ Dispensable d w) : H d z :=
  q.eqH.trans (((oneArm (.refl _ _) p q (approxTrans i j) c).2.interval i j).eqH)

theorem Dispensable.chain (h : Dispensable d e) (k : Dispensable e t) : Dispensable d t := by
  induction h with
  | nil => exact k
  | next f v _ i => exact .next f v (i k)

theorem Dispensable.context {C} (h : Dispensable d e) (s : Slot C) :
    Dispensable (C d) (C e) := by
  have lift {x y z} (p : Clip x y z) : Clip (C x) (C y) (C z) := by
    induction s with
    | hole => exact p
    | abs _ i => exact .abs i
    | left _ _ i => exact .left _ i
    | right _ _ i => exact .right _ i
  induction h with
  | nil => exact .nil _
  | next f k _ i => exact .next (lift f) (s.sync f.raw.1 k) i

theorem Dispensable.drop (a t : Tm) : Dispensable (Thunk.wrap a t) t := by
  have h := Paired.beta (pairRefl (.refl false (wk t))) (pairRefl (blank a))
  rw [inst_wk,inst_wk] at h
  have e := Dispensable.atSlot .hole (wk t) a (h.sync.mpr (.refl _))
  rwa [inst_wk] at e

open FixedOperator Tm

theorem early {a b l r : Tm} {forward : Bool}
    (m : if forward then Turns 2 (ap D a) (ap D b) else Turns 2 (ap D b) (ap D a))
    (p : Red a l) (q : Red b r) (i : Approx l z) (j : Approx z r)
    (c : if forward then Dispensable (ap D a) (ap D l) else Dispensable (ap D b) (ap D r)) :
    H (ap D a) (ap D z) := by
  have f : Approx (ap D l) (ap D z) := .app (.refl _ _) i
  have g : Approx (ap D z) (ap D r) := .app (.refl _ _) j
  cases forward with
  | true => exact oneArmInterval (m.red.trans q.apR) p.apR f g (.inr c)
  | false => exact m.red.eqH.symm.trans (oneArmInterval q.apR (m.red.trans p.apR) f g (.inl c))

end RangeH.Marks.Clock.TwoEvent.History
