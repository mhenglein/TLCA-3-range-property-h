import RangeH.Guard
/- Small object-language programs. A judgment C u v supplies an actual
closed lambda term, working uniformly for every member of a family.
Its evaluation guarantee is directed finite β reduction. -/
namespace RangeH
namespace Code
open Tm Guard

def C {A : Type} (u v : A → Tm) : Prop :=
  ∃ t, Closed t ∧ ∀ i, Red (ap t (u i)) (v i)

variable {A B : Type} {u f g h : A → Tm}

theorem embed {x} (hx : Closed x) (n) : Bdd n x := by
  rw [← hx.weak id]
  exact hx.mapRen (r := id) (fun i hi => by omega)

theorem C.arg (u : A → Tm) : C u u :=
  ⟨ident,Nat.zero_lt_succ _,fun i => Red.beta (v 0) (u i)⟩

theorem C.lit {t} (c : Closed t) : C u (fun _ => t) := by
  refine ⟨lam t,embed c 1,fun i => ?_⟩
  have r := Red.beta t (u i)
  rw [inst,c.fixed] at r
  exact r

theorem C.post (a : C u f) (r : ∀ i, Red (f i) (g i)) : C u g := by
  obtain ⟨t,c,h⟩ := a
  exact ⟨t,c,fun i => (h i).trans (r i)⟩

theorem C.change (a : C u f) (k : B → A) : C (fun i => u (k i)) (fun i => f (k i)) := by
  obtain ⟨t,c,h⟩ := a
  exact ⟨t,c,fun i => h (k i)⟩

theorem C.app (a : C u f) (b : C u g) : C u (fun i => ap (f i) (g i)) := by
  obtain ⟨t,c,p⟩ := a
  obtain ⟨w,d,q⟩ := b
  refine ⟨lam (ap (ap t (v 0)) (ap w (v 0))), ?_, ?_⟩
  · exact ⟨⟨embed c _,Nat.zero_lt_succ _⟩,⟨embed d _,Nat.zero_lt_succ _⟩⟩
  · intro i
    refine (Red.beta _ _).trans ?_
    change Red (ap (ap (sub _ t) (u i)) (ap (sub _ w) (u i))) _
    rw [c.fixed,d.fixed]
    exact (p i).ap (q i)

theorem C.thenC (a : C u f) (b : C f g) : C u g := by
  obtain ⟨t,c,h⟩ := b
  exact ((C.lit c).app a).post h

theorem boxSub (s : Env) (a b) : sub s (box a b) = box (sub s a) (sub s b) := by
  simp only [box,sub,sub_wk]
  rfl

theorem boxBdd {a b n} (ha : Bdd n a) (hb : Bdd n b) : Bdd n (box a b) :=
  ⟨⟨Nat.zero_lt_succ _,ha.mapRen (r := Nat.succ) (fun _ h => Nat.succ_lt_succ h)⟩,
    hb.mapRen (r := Nat.succ) (fun _ h => Nat.succ_lt_succ h)⟩

theorem boxRed {a b c d} (p : Red a c) (q : Red b d) : Red (box a b) (box c d) :=
  .lam (.ap (.ap (.refl _) (p.mapRen Nat.succ)) (q.mapRen Nat.succ))

theorem C.duo (a : C u f) (b : C u g) : C u (fun i => box (f i) (g i)) := by
  obtain ⟨t,c,p⟩ := a
  obtain ⟨w,d,q⟩ := b
  refine ⟨lam (box (ap t (v 0)) (ap w (v 0))),?_,?_⟩
  · exact boxBdd (a := ap t (v 0)) (b := ap w (v 0)) ⟨embed c _,Nat.zero_lt_succ _⟩
      ⟨embed d _,Nat.zero_lt_succ _⟩
  · intro i
    refine (Red.beta _ _).trans ?_
    rw [inst,boxSub]
    change Red (box (ap (sub _ t) (u i)) (ap (sub _ w) (u i))) _
    rw [c.fixed,d.fixed]
    exact boxRed (p i) (q i)

theorem boxRun (x y t) : Red (ap (box x y) t) (ap (ap t x) y) := by
  refine (Red.beta _ _).trans ?_
  change Red (ap (ap t (inst (wk x) t)) (inst (wk y) t)) _
  rw [inst_wk,inst_wk]
  exact .refl _

theorem chooseL (a b) : Red (ap (ap (pick false) a) b) a := by
  refine ((Red.beta (lam (v 1)) a).ap (.refl b)).trans ?_
  have p := Red.beta (wk a) b
  rw [inst_wk] at p
  exact p

theorem chooseR (a b) : Red (ap (ap (pick true) a) b) b :=
  ((Red.beta (lam (v 0)) a).ap (.refl b)).trans (Red.beta (v 0) b)

theorem projL (a b) : Red (ap (box a b) (pick false)) a :=
  (boxRun _ _ _).trans (chooseL _ _)
theorem projR (a b) : Red (ap (box a b) (pick true)) b :=
  (boxRun _ _ _).trans (chooseR _ _)

theorem C.fst (p : C u (fun i => box (f i) (g i))) : C u f :=
  (p.app (C.lit (pickClosed false))).post (fun _ => projL _ _)

theorem C.snd (p : C u (fun i => box (f i) (g i))) : C u g :=
  (p.app (C.lit (pickClosed true))).post (fun _ => projR _ _)

def cut (u : A → Tm) (b : A → Bool) (k : Bool) : {i // b i = k} → Tm :=
  fun j => u j.val

theorem C.branch {b : A → Bool} (p : C u (fun i => pick (b i)))
    (l : C (cut u b false) (cut f b false)) (r : C (cut u b true) (cut f b true)) :
    C u f := by
  obtain ⟨t,c,ht⟩ := l
  obtain ⟨s,d,hs⟩ := r
  have a := (C.lit c).app (C.arg u)
  have z := (C.lit d).app (C.arg u)
  refine ((p.app a).app z).post ?_
  intro i
  cases h : b i with
  | false => exact (chooseL _ _).trans (ht ⟨i,h⟩)
  | true => exact (chooseR _ _).trans (hs ⟨i,h⟩)

/-- 'loop t' satisfies (loop t) u →* t ⟨loop t,u⟩, starting with a
head redex. Its syntax is also used for unbounded search. -/
def recBody (t : Tm) := lam (ap t (box (ap (v 1) (v 1)) (v 0)))
def loop (t : Tm) := ap (lam (recBody t)) (lam (recBody t))

theorem loopClosed {t} (h : Closed t) : Closed (loop t) := by
  have b : Closed (lam (recBody t)) :=
    ⟨embed h _,boxBdd (a := ap (v 1) (v 1)) (b := v 0) (by simp [Bdd]) (by simp [Bdd])⟩
  exact ⟨b,b⟩

theorem unroll {t} (h : Closed t) (u) :
    Red (ap (inst (recBody t) (lam (recBody t))) u) (ap t (box (loop t) u)) := by
  unfold inst
  rw [recBody,sub,sub,h.fixed,boxSub]
  change Red (ap (lam (ap t (box (wk (loop t)) (v 0)))) u) _
  refine (Red.beta _ _).trans ?_
  rw [inst,sub,h.fixed,boxSub]
  change Red (ap t (box (inst (wk (loop t)) u) u)) _
  rw [inst_wk]
  exact .refl _

theorem loopRed {t} (h : Closed t) (u) :
    Red (ap (loop t) u) (ap t (box (loop t) u)) :=
  ((Red.beta _ _).ap (.refl u)).trans (unroll h u)

/-- Construct a recursive program by validating one uniform body on
all pairs of a candidate recursive function and an input. Its contract
may assume only the strictly smaller recursive calls. -/
theorem C.recursive (u f : A → Tm) (size : A → Nat)
    (body : ∀ {I : Type} {x : I → Tm} (a : I → A) (r : I → Tm),
      C x r → C x (fun i => u (a i)) →
      (∀ i b, size b < size (a i) → Red (ap (r i) (u b)) (f b)) →
      C x (fun i => f (a i))) : C u f := by
  let D := {p : Tm × A // ∀ b, size b < size p.2 → Red (ap p.1 (u b)) (f b)}
  let arg : D → Tm := fun d => box d.val.1 (u d.val.2)
  have q := C.arg arg
  obtain ⟨t,ct,ht⟩ := body (x := arg) (fun (d : D) => d.val.2) (fun (d : D) => d.val.1)
    (C.fst (f := fun (d : D) => d.val.1) (g := fun (d : D) => u d.val.2) q)
    (C.snd (f := fun (d : D) => d.val.1) (g := fun (d : D) => u d.val.2) q) (fun d => d.property)
  refine ⟨loop t,loopClosed ct,?_⟩
  suffices ∀ n a, size a < n → Red (ap (loop t) (u a)) (f a) from
    fun a => this _ a (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro a h; omega
  | succ n ih =>
    intro a h
    exact (loopRed ct _).trans (ht ⟨(loop t,a),fun b hb => ih b (Nat.lt_of_lt_of_le hb (Nat.le_of_lt_succ h))⟩)

end Code
end RangeH
