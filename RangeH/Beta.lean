import RangeH.Syntax

namespace RangeH

open Tm

/- Parallel beta reduction.  The beta constructor reduces the body and the
   argument in parallel before substituting them. -/
inductive Par : Tm → Tm → Prop where
  | var (i : Nat) : Par (v i) (v i)
  | ap {f g x y : Tm} (hf : Par f g) (hx : Par x y) :
      Par (ap f x) (ap g y)
  | lam {b c : Tm} (hb : Par b c) : Par (lam b) (lam c)
  | beta {b c x y : Tm} (hb : Par b c) (hx : Par x y) :
      Par (ap (lam b) x) (inst c y)

/- The reflexive-transitive closure of parallel reduction. -/
inductive Red : Tm → Tm → Prop where
  | refl (t : Tm) : Red t t
  | step {a b c : Tm} (ha : Par a b) (hb : Red b c) : Red a c

namespace Par

theorem refl : ∀ t : Tm, Par t t
  | Tm.v i => Par.var i
  | Tm.ap f x => Par.ap (refl f) (refl x)
  | Tm.lam b => Par.lam (refl b)

theorem red {a b : Tm} (h : Par a b) : Red a b :=
  .step h (.refl _)

theorem mapRen {a b : Tm} (h : Par a b) (r : Nat → Nat) :
    Par (ren r a) (ren r b) := by
  induction h generalizing r with
  | var i => exact Par.var _
  | ap hf hx ihf ihx => exact Par.ap (ihf r) (ihx r)
  | lam hb ih => exact Par.lam (ih (inc r))
  | @beta b c x y hb hx ihb ihx =>
      simpa only [ren, ren_inst] using
        (Par.beta (ihb (inc r)) (ihx r))

theorem mapSub {a b : Tm} (h : Par a b) {s r : Env}
    (hs : ∀ i, Par (s i) (r i)) :
    Par (sub s a) (sub r b) := by
  induction h generalizing s r with
  | var i => exact hs i
  | ap hf hx ihf ihx => exact Par.ap (ihf hs) (ihx hs)
  | @lam b c hb ih =>
      apply Par.lam
      apply ih
      intro i
      cases i with
      | zero => exact Par.var 0
      | succ i =>
          simpa [up, push] using (hs i).mapRen Nat.succ
  | @beta b c x y hb hx ihb ihx =>
      have hb' : Par (sub (up s) b) (sub (up r) c) :=
        ihb (s := up s) (r := up r) (by
          intro i
          cases i with
          | zero => exact Par.var 0
          | succ i =>
              simpa [up, push] using (hs i).mapRen Nat.succ)
      have hx' : Par (sub s x) (sub r y) :=
        ihx hs
      simpa only [sub, sub_inst] using (Par.beta hb' hx')

/- A complete development contracts every redex after recursively developing
   its body and argument. -/
def complete : Tm → Tm
  | Tm.v i => Tm.v i
  | Tm.lam b => Tm.lam (complete b)
  | Tm.ap (Tm.lam b) x => inst (complete b) (complete x)
  | Tm.ap f x => Tm.ap (complete f) (complete x)

theorem complete_refl (t : Tm) : Par t (complete t) := by
  induction t with
  | v i => exact Par.var i
  | lam b ih => exact Par.lam ih
  | ap f x ihf ihx =>
      cases f with
      | v i => simpa [complete] using Par.ap ihf ihx
      | ap f a => simpa [complete] using Par.ap ihf ihx
      | lam b =>
          cases ihf with
          | lam ihb => exact Par.beta ihb ihx

theorem complete_of_par {a b : Tm} (h : Par a b) :
    Par b (complete a) := by
  induction h with
  | var i => exact Par.var i
  | @ap f g x y hf hx ihf ihx =>
      cases f with
      | v i => simpa [complete] using Par.ap ihf ihx
      | ap f x => simpa [complete] using Par.ap ihf ihx
      | lam b =>
          cases hf with
          | lam hbc =>
              cases ihf with
              | lam ihbc =>
                  exact Par.beta ihbc ihx
  | lam hb ih => exact Par.lam ih
  | @beta b c x y hb hx ihb ihx =>
      exact Par.mapSub ihb (s := push y v) (r := push (complete x) v) (by
        intro i
        cases i with
        | zero => exact ihx
        | succ i => exact Par.var i)

theorem diamond {a b c : Tm} (h : Par a b) (k : Par a c) :
    ∃ d, Par b d ∧ Par c d := by
  exact ⟨complete a, complete_of_par h, complete_of_par k⟩

end Par

namespace Red

theorem trans {a b c : Tm} (h : Red a b) (k : Red b c) : Red a c := by
  induction h with
  | refl => exact k
  | step ha hb ih => exact .step ha (ih k)

theorem apL {a b c : Tm} (h : Red a b) : Red (Tm.ap a c) (Tm.ap b c) := by
  induction h with
  | refl => exact Red.refl _
  | step ha hb ih => exact Red.step (Par.ap ha (Par.refl _)) ih

theorem apR {a b c : Tm} (h : Red a b) : Red (Tm.ap c a) (Tm.ap c b) := by
  induction h with
  | refl => exact Red.refl _
  | step ha hb ih => exact Red.step (Par.ap (Par.refl _) ha) ih

theorem ap {a b c d : Tm} (hf : Red a b) (hx : Red c d) :
    Red (Tm.ap a c) (Tm.ap b d) := by
  exact trans (apL hf) (apR hx)

theorem lam {a b : Tm} (h : Red a b) : Red (Tm.lam a) (Tm.lam b) := by
  induction h with
  | refl => exact Red.refl _
  | step ha hb ih => exact Red.step (Par.lam ha) ih

theorem beta (b x : Tm) : Red (Tm.ap (Tm.lam b) x) (inst b x) :=
  Par.red (Par.beta (Par.refl b) (Par.refl x))

theorem mapRen {a b : Tm} (h : Red a b) (r : Nat → Nat) :
    Red (ren r a) (ren r b) := by
  induction h generalizing r with
  | refl => exact Red.refl _
  | step ha hb ih => exact Red.step (ha.mapRen r) (ih r)

private theorem uniformSub (t : Tm) {s r : Env}
    (hs : ∀ i, Red (s i) (r i)) :
    Red (sub s t) (sub r t) := by
  induction t generalizing s r with
  | v i => exact hs i
  | ap f x ihf ihx => exact Red.ap (ihf hs) (ihx hs)
  | lam b ih =>
      apply Red.lam
      apply ih (s := up s) (r := up r)
      intro i
      cases i with
      | zero => exact Red.refl _
      | succ i => exact Red.mapRen (hs i) Nat.succ

theorem mapSub {a b : Tm} (h : Red a b) {s r : Env}
    (hs : ∀ i, Red (s i) (r i)) :
    Red (sub s a) (sub r b) := by
  induction h generalizing s r with
  | refl => exact uniformSub _ hs
  | @step a b c ha hb ih =>
      have h₁ : Red (sub s a) (sub s b) :=
        Par.red (Par.mapSub ha (s := s) (r := s) (fun i => Par.refl _))
      have h₂ : Red (sub s b) (sub r b) := uniformSub b hs
      have h₃ : Red (sub r b) (sub r c) :=
        ih (s := r) (r := r) (fun i => Red.refl _)
      exact h₁.trans (h₂.trans h₃)

private theorem strip {a a' b : Tm} (ha : Par a a') (h : Red a b) :
    ∃ d, Red a' d ∧ Red b d := by
  induction h generalizing a' with
  | refl => exact ⟨a', .refl _, ha.red⟩
  | @step a b c hb hc ih =>
      obtain ⟨d, h₁, h₂⟩ := Par.diamond ha hb
      obtain ⟨e, h₃, h₄⟩ := ih h₂
      exact ⟨e, h₁.red.trans h₃, h₄⟩

theorem join {a b c : Tm} (h : Red a b) (k : Red a c) :
    ∃ d, Red b d ∧ Red c d := by
  induction k generalizing b with
  | refl => exact ⟨b, .refl _, h⟩
  | @step a a' c ha hc ih =>
      obtain ⟨d, h₁, h₂⟩ := strip ha h
      obtain ⟨e, h₃, h₄⟩ := ih h₁
      exact ⟨e, h₂.trans h₃, h₄⟩

private theorem parBdd {a b : Tm} (h : Par a b) {n : Nat} (ha : Bdd n a) :
    Bdd n b := by
  induction h generalizing n with
  | var i => exact ha
  | ap hf hx ihf ihx => exact ⟨ihf ha.1, ihx ha.2⟩
  | lam hb ih => exact ih (n := n + 1) ha
  | @beta b c x y hb hx ihb ihx =>
      apply Bdd.mapSub (ihb (n := n + 1) ha.1) (s := push y v)
      intro i hi
      cases i with
      | zero => exact ihx ha.2
      | succ i => exact Nat.lt_of_succ_lt_succ hi

theorem bdd {a b : Tm} (h : Red a b) {n : Nat} (ha : Bdd n a) :
    Bdd n b := by
  induction h generalizing n with
  | refl => exact ha
  | step hp hr ih => exact ih (parBdd hp ha)

end Red

end RangeH
